import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Rows105
namespace O08DMod105
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q105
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
def initB2Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P3) (sumL r N3)
noncomputable def initB2 : ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk2 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB3Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P4) (sumL r N4), sb (24 * len 2) (sumL r P5) (sumL r N5))
noncomputable def initB3 : (ℕ × ℕ) := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk3 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB4Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7))
noncomputable def initB4 : (ℕ × ℕ) := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB5Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P8) (sumL r N8), sb (24 * len 2) (sumL r P9) (sumL r N9)), (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11)))
noncomputable def initB5 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P12) (sumL r N12)
noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P13) (sumL r N13), sb (24 * len 2) (sumL r P14) (sumL r N14))
noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk7 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB8Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P15) (sumL r N15)
noncomputable def initB8 : ℕ := initB8Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk8 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB8) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB9Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P16) (sumL r N16), sb (24 * len 2) (sumL r P17) (sumL r N17))
noncomputable def initB9 : (ℕ × ℕ) := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB10Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19))
noncomputable def initB10 : (ℕ × ℕ) := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB11Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P20) (sumL r N20), sb (24 * len 2) (sumL r P21) (sumL r N21)), (sb (24 * len 2) (sumL r P22) (sumL r N22), sb (24 * len 2) (sumL r P23) (sumL r N23)))
noncomputable def initB11 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB11 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB11 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b11GetLW (i : ℕ) : LeafWin := b11LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11F0 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB12Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P24) (sumL r N24)
noncomputable def initB12 : ℕ := initB12Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk12 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB13Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P25) (sumL r N25), sb (24 * len 2) (sumL r P26) (sumL r N26))
noncomputable def initB13 : (ℕ × ℕ) := initB13Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk13 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB14Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P27) (sumL r N27)
noncomputable def initB14 : ℕ := initB14Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk14 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB15Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29))
noncomputable def initB15 : (ℕ × ℕ) := initB15Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk15 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB16Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31))
noncomputable def initB16 : (ℕ × ℕ) := initB16Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk16 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB16) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB17Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P32) (sumL r N32), sb (24 * len 2) (sumL r P33) (sumL r N33)), (sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35)))
noncomputable def initB17 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB17Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB17 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB17 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b17GetLW (i : ℕ) : LeafWin := b17LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17F0 : { r : List (ℕ × ℕ) // r = finChunk b17GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b17GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB18Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P36) (sumL r N36)
noncomputable def initB18 : ℕ := initB18Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk18 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB18) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB19Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P37) (sumL r N37), sb (24 * len 2) (sumL r P38) (sumL r N38))
noncomputable def initB19 : (ℕ × ℕ) := initB19Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk19 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB19) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB20Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P39) (sumL r N39)
noncomputable def initB20 : ℕ := initB20Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk20 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB20) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB21Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P40) (sumL r N40), sb (24 * len 2) (sumL r P41) (sumL r N41))
noncomputable def initB21 : (ℕ × ℕ) := initB21Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk21 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB21) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB22Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P42) (sumL r N42), sb (24 * len 2) (sumL r P43) (sumL r N43))
noncomputable def initB22 : (ℕ × ℕ) := initB22Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk22 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB22) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB23Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P44) (sumL r N44), sb (24 * len 2) (sumL r P45) (sumL r N45)), (sb (24 * len 2) (sumL r P46) (sumL r N46), sb (24 * len 2) (sumL r P47) (sumL r N47)))
noncomputable def initB23 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB23Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB23 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB23 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b23GetLW (i : ℕ) : LeafWin := b23LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23F0 : { r : List (ℕ × ℕ) // r = finChunk b23GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b23GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel


end Q105
end
end O08DMod105

namespace O08DMod105
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q105
private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q105 lastLoV_q105) fun loTab =>
  bindZ (buildLinTabS hiLineW_q105 lastHiV_q105) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (blkL blk1.1 0), (blkL blk1.1 1), (blkL blk2.1 0), (blkL blk3.1 0), (blkL blk3.1 1), (blkL blk4.1 0), (blkL blk4.1 1), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (blkL blk6.1 0), (blkL blk7.1 0), (blkL blk7.1 1), (blkL blk8.1 0), (blkL blk9.1 0), (blkL blk9.1 1), (blkL blk10.1 0), (blkL blk10.1 1), (g1 b11F0.1 0), (g1 b11F0.1 1), (g1 b11F0.1 2), (g1 b11F0.1 3), (blkL blk12.1 0), (blkL blk13.1 0), (blkL blk13.1 1), (blkL blk14.1 0), (blkL blk15.1 0), (blkL blk15.1 1), (blkL blk16.1 0), (blkL blk16.1 1), (g1 b17F0.1 0), (g1 b17F0.1 1), (g1 b17F0.1 2), (g1 b17F0.1 3), (blkL blk18.1 0), (blkL blk19.1 0), (blkL blk19.1 1), (blkL blk20.1 0), (blkL blk21.1 0), (blkL blk21.1 1), (blkL blk22.1 0), (blkL blk22.1 1), (g1 b23F0.1 0), (g1 b23F0.1 1), (g1 b23F0.1 2), (g1 b23F0.1 3)⟩ ⟨(blkH blk0.1 0), (blkH blk1.1 0), (blkH blk1.1 1), (blkH blk2.1 0), (blkH blk3.1 0), (blkH blk3.1 1), (blkH blk4.1 0), (blkH blk4.1 1), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (blkH blk6.1 0), (blkH blk7.1 0), (blkH blk7.1 1), (blkH blk8.1 0), (blkH blk9.1 0), (blkH blk9.1 1), (blkH blk10.1 0), (blkH blk10.1 1), (g2 b11F0.1 0), (g2 b11F0.1 1), (g2 b11F0.1 2), (g2 b11F0.1 3), (blkH blk12.1 0), (blkH blk13.1 0), (blkH blk13.1 1), (blkH blk14.1 0), (blkH blk15.1 0), (blkH blk15.1 1), (blkH blk16.1 0), (blkH blk16.1 1), (g2 b17F0.1 0), (g2 b17F0.1 1), (g2 b17F0.1 2), (g2 b17F0.1 3), (blkH blk18.1 0), (blkH blk19.1 0), (blkH blk19.1 1), (blkH blk20.1 0), (blkH blk21.1 0), (blkH blk21.1 1), (blkH blk22.1 0), (blkH blk22.1 1), (g2 b23F0.1 0), (g2 b23F0.1 1), (g2 b23F0.1 2), (g2 b23F0.1 3)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 0) (blkL blk0.1 0) (blkH blk0.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB0 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.1.1.1 := by
    intro M _hM
    dsimp only [initB0, initB0Fn]
    have c0 := sumL_eq (hre_M M) (sgn 0 0 0 0) P0 _ (fl0 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 0 0) (SA 0 0 0 0) initB0 blk0.1 blk0.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow] at htf
    rw [hz, ← htf]
    exact fl0 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block1_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0 0) (blkL blk1.1 0) (blkH blk1.1 0) ∧ tPair G M96 (sgn 2 0 0 0) (blkL blk1.1 1) (blkH blk1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB1 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.1.2 := by
    intro M hM
    dsimp only [initB1, initB1Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0 0) P1 N1 _ (fl1 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0 0) P2 N2 _ (fl2 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 0 0) (sgn 2 0 0 0) (SA 1 0 0 0) (SA 2 0 0 0) initB1 blk1.1 blk1.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl1 _, fl2 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0 0) (blkL blk2.1 0) (blkH blk2.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB2 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.1.1 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0 0) P3 N3 _ (fl3 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0 0) (SA 0 1 0 0) initB2 blk2.1 blk2.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl3 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0 0) (blkL blk3.1 0) (blkH blk3.1 0) ∧ tPair G M96 (sgn 2 1 0 0) (blkL blk3.1 1) (blkH blk3.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.1.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0 0) P4 N4 _ (fl4 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0 0) P5 N5 _ (fl5 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 0 0) (sgn 2 1 0 0) (SA 1 1 0 0) (SA 2 1 0 0) initB3 blk3.1 blk3.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl4 _, fl5 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 2 0 0) (blkL blk4.1 0) (blkH blk4.1 0) ∧ tPair G M96 (sgn 0 3 0 0) (blkL blk4.1 1) (blkH blk4.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB4 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2).re.1, (((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2).im.1⟩ : Qi (ZMod M)) := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 2 0 0) P6 N6 _ (fl6 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 0 3 0 0) P7 N7 _ (fl7 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 0 2 0 0) (sgn 0 3 0 0) (SA 0 2 0 0) (SA 0 3 0 0) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl6 _, fl7 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 2 0 0) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 2 2 0 0) (g1 b5F0.1 1) (g2 b5F0.1 1) ∧ tPair G M96 (sgn 1 3 0 0) (g1 b5F0.1 2) (g2 b5F0.1 2) ∧ tPair G M96 (sgn 2 3 0 0) (g1 b5F0.1 3) (g2 b5F0.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (castW (fun x : ℕ => (x : ZMod M))) initB5 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2).re.2, (((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2).im.2⟩ : Qi (Qw (ZMod M))) := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 2 0 0) P8 N8 _ (fl8 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 2 0 0) P9 N9 _ (fl9 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 1 3 0 0) P10 N10 _ (fl10 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 2 3 0 0) P11 N11 _ (fl11 _)
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Qw (ZMod M))), z = castI (castW (fun x : ℕ => (x : ZMod M))) initB5 ^ k → z.re.re = sumK G k M (sgn 1 2 0 0) ∧ z.re.im = sumK G k M (sgn 2 2 0 0) ∧ z.im.re = sumK G k M (sgn 1 3 0 0) ∧ z.im.im = sumK G k M (sgn 2 3 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
    exact ⟨fl8 _, fl9 _, fl10 _, fl11 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (Qw (ZMod M))) (fun N => qiOps (qwOps (natOpsZ N))) (fun M => castI (castW (fun z : ℕ => (z : ZMod M)))) (fun N M hM => qiGood (qwGood (natGoodZ hM))) 4 get_Qi_Qw initB5 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b5GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Qw v1 i) (get_Qi_Qw v2 i) (get_Qi_Qw v3 i) (get_Qi_Qw v4 i) (get_Qi_Qw v5 i) (get_Qi_Qw v6 i) (get_Qi_Qw v7 i) := fun i hi => by dsimp only [b5GetLW]; rw [b5LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 2 0 0) (SA 1 2 0 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mk (sgn 2 2 0 0) (SA 2 2 0 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b5F0.2) (fHi 1 b5F0.2),
    mk (sgn 1 3 0 0) (SA 1 3 0 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b5F0.2) (fHi 2 b5F0.2),
    mk (sgn 2 3 0 0) (SA 2 3 0 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b5F0.2) (fHi 3 b5F0.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1 0) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1 0) P12 N12 _ (fl12 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1 0) (SA 0 0 1 0) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl12 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1 0) (blkL blk7.1 0) (blkH blk7.1 0) ∧ tPair G M96 (sgn 2 0 1 0) (blkL blk7.1 1) (blkH blk7.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1 0) P13 N13 _ (fl13 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1 0) P14 N14 _ (fl14 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1 0) (sgn 2 0 1 0) (SA 1 0 1 0) (SA 2 0 1 0) initB7 blk7.1 blk7.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl13 _, fl14 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1 0) (blkL blk8.1 0) (blkH blk8.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB8 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.1.1 := by
    intro M hM
    dsimp only [initB8, initB8Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1 0) P15 N15 _ (fl15 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1 0) (SA 0 1 1 0) initB8 blk8.1 blk8.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl15 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1 0) (blkL blk9.1 0) (blkH blk9.1 0) ∧ tPair G M96 (sgn 2 1 1 0) (blkL blk9.1 1) (blkH blk9.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB9 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.1.2 := by
    intro M hM
    dsimp only [initB9, initB9Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1 0) P16 N16 _ (fl16 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1 0) P17 N17 _ (fl17 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1 0) (sgn 2 1 1 0) (SA 1 1 1 0) (SA 2 1 1 0) initB9 blk9.1 blk9.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl16 _, fl17 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 2 1 0) (blkL blk10.1 0) (blkH blk10.1 0) ∧ tPair G M96 (sgn 0 3 1 0) (blkL blk10.1 1) (blkH blk10.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB10 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2).re.1, (((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2).im.1⟩ : Qi (ZMod M)) := by
    intro M hM
    dsimp only [initB10, initB10Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 2 1 0) P18 N18 _ (fl18 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 0 3 1 0) P19 N19 _ (fl19 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 0 2 1 0) (sgn 0 3 1 0) (SA 0 2 1 0) (SA 0 3 1 0) initB10 blk10.1 blk10.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl18 _, fl19 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 2 1 0) (g1 b11F0.1 0) (g2 b11F0.1 0) ∧ tPair G M96 (sgn 2 2 1 0) (g1 b11F0.1 1) (g2 b11F0.1 1) ∧ tPair G M96 (sgn 1 3 1 0) (g1 b11F0.1 2) (g2 b11F0.1 2) ∧ tPair G M96 (sgn 2 3 1 0) (g1 b11F0.1 3) (g2 b11F0.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (castW (fun x : ℕ => (x : ZMod M))) initB11 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2).re.2, (((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2).im.2⟩ : Qi (Qw (ZMod M))) := by
    intro M hM
    dsimp only [initB11, initB11Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 2 1 0) P20 N20 _ (fl20 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 2 1 0) P21 N21 _ (fl21 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 1 3 1 0) P22 N22 _ (fl22 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 2 3 1 0) P23 N23 _ (fl23 _)
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Qw (ZMod M))), z = castI (castW (fun x : ℕ => (x : ZMod M))) initB11 ^ k → z.re.re = sumK G k M (sgn 1 2 1 0) ∧ z.re.im = sumK G k M (sgn 2 2 1 0) ∧ z.im.re = sumK G k M (sgn 1 3 1 0) ∧ z.im.im = sumK G k M (sgn 2 3 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
    exact ⟨fl20 _, fl21 _, fl22 _, fl23 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (Qw (ZMod M))) (fun N => qiOps (qwOps (natOpsZ N))) (fun M => castI (castW (fun z : ℕ => (z : ZMod M)))) (fun N M hM => qiGood (qwGood (natGoodZ hM))) 4 get_Qi_Qw initB11 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b11GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Qw v1 i) (get_Qi_Qw v2 i) (get_Qi_Qw v3 i) (get_Qi_Qw v4 i) (get_Qi_Qw v5 i) (get_Qi_Qw v6 i) (get_Qi_Qw v7 i) := fun i hi => by dsimp only [b11GetLW]; rw [b11LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 2 1 0) (SA 1 2 1 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b11F0.2) (fHi 0 b11F0.2),
    mk (sgn 2 2 1 0) (SA 2 2 1 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b11F0.2) (fHi 1 b11F0.2),
    mk (sgn 1 3 1 0) (SA 1 3 1 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b11F0.2) (fHi 2 b11F0.2),
    mk (sgn 2 3 1 0) (SA 2 3 1 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b11F0.2) (fHi 3 b11F0.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block12_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 1) (blkL blk12.1 0) (blkH blk12.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB12 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1.1 := by
    intro M hM
    dsimp only [initB12, initB12Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 0 1) P24 N24 _ (fl24 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 0 1) (SA 0 0 0 1) initB12 blk12.1 blk12.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl24 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block13_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0 1) (blkL blk13.1 0) (blkH blk13.1 0) ∧ tPair G M96 (sgn 2 0 0 1) (blkL blk13.1 1) (blkH blk13.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB13 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1.2 := by
    intro M hM
    dsimp only [initB13, initB13Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0 1) P25 N25 _ (fl25 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0 1) P26 N26 _ (fl26 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 0 1) (sgn 2 0 0 1) (SA 1 0 0 1) (SA 2 0 0 1) initB13 blk13.1 blk13.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl25 _, fl26 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block14_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0 1) (blkL blk14.1 0) (blkH blk14.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB14 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.1.1 := by
    intro M hM
    dsimp only [initB14, initB14Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0 1) P27 N27 _ (fl27 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0 1) (SA 0 1 0 1) initB14 blk14.1 blk14.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl27 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block15_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0 1) (blkL blk15.1 0) (blkH blk15.1 0) ∧ tPair G M96 (sgn 2 1 0 1) (blkL blk15.1 1) (blkH blk15.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB15 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.1.2 := by
    intro M hM
    dsimp only [initB15, initB15Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0 1) P28 N28 _ (fl28 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0 1) P29 N29 _ (fl29 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 0 1) (sgn 2 1 0 1) (SA 1 1 0 1) (SA 2 1 0 1) initB15 blk15.1 blk15.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl28 _, fl29 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block16_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 2 0 1) (blkL blk16.1 0) (blkH blk16.1 0) ∧ tPair G M96 (sgn 0 3 0 1) (blkL blk16.1 1) (blkH blk16.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB16 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2).re.1, (((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2).im.1⟩ : Qi (ZMod M)) := by
    intro M hM
    dsimp only [initB16, initB16Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 2 0 1) P30 N30 _ (fl30 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 0 3 0 1) P31 N31 _ (fl31 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 0 2 0 1) (sgn 0 3 0 1) (SA 0 2 0 1) (SA 0 3 0 1) initB16 blk16.1 blk16.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl30 _, fl31 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block17_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 2 0 1) (g1 b17F0.1 0) (g2 b17F0.1 0) ∧ tPair G M96 (sgn 2 2 0 1) (g1 b17F0.1 1) (g2 b17F0.1 1) ∧ tPair G M96 (sgn 1 3 0 1) (g1 b17F0.1 2) (g2 b17F0.1 2) ∧ tPair G M96 (sgn 2 3 0 1) (g1 b17F0.1 3) (g2 b17F0.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (castW (fun x : ℕ => (x : ZMod M))) initB17 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2).re.2, (((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2).im.2⟩ : Qi (Qw (ZMod M))) := by
    intro M hM
    dsimp only [initB17, initB17Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 2 0 1) P32 N32 _ (fl32 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 2 0 1) P33 N33 _ (fl33 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 1 3 0 1) P34 N34 _ (fl34 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 2 3 0 1) P35 N35 _ (fl35 _)
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Qw (ZMod M))), z = castI (castW (fun x : ℕ => (x : ZMod M))) initB17 ^ k → z.re.re = sumK G k M (sgn 1 2 0 1) ∧ z.re.im = sumK G k M (sgn 2 2 0 1) ∧ z.im.re = sumK G k M (sgn 1 3 0 1) ∧ z.im.im = sumK G k M (sgn 2 3 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
    exact ⟨fl32 _, fl33 _, fl34 _, fl35 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (Qw (ZMod M))) (fun N => qiOps (qwOps (natOpsZ N))) (fun M => castI (castW (fun z : ℕ => (z : ZMod M)))) (fun N M hM => qiGood (qwGood (natGoodZ hM))) 4 get_Qi_Qw initB17 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b17GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Qw v1 i) (get_Qi_Qw v2 i) (get_Qi_Qw v3 i) (get_Qi_Qw v4 i) (get_Qi_Qw v5 i) (get_Qi_Qw v6 i) (get_Qi_Qw v7 i) := fun i hi => by dsimp only [b17GetLW]; rw [b17LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 2 0 1) (SA 1 2 0 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b17F0.2) (fHi 0 b17F0.2),
    mk (sgn 2 2 0 1) (SA 2 2 0 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b17F0.2) (fHi 1 b17F0.2),
    mk (sgn 1 3 0 1) (SA 1 3 0 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b17F0.2) (fHi 2 b17F0.2),
    mk (sgn 2 3 0 1) (SA 2 3 0 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b17F0.2) (fHi 3 b17F0.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block18_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1 1) (blkL blk18.1 0) (blkH blk18.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB18 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.1 := by
    intro M hM
    dsimp only [initB18, initB18Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1 1) P36 N36 _ (fl36 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1 1) (SA 0 0 1 1) initB18 blk18.1 blk18.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl36 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block19_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1 1) (blkL blk19.1 0) (blkH blk19.1 0) ∧ tPair G M96 (sgn 2 0 1 1) (blkL blk19.1 1) (blkH blk19.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB19 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.2 := by
    intro M hM
    dsimp only [initB19, initB19Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1 1) P37 N37 _ (fl37 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1 1) P38 N38 _ (fl38 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1 1) (sgn 2 0 1 1) (SA 1 0 1 1) (SA 2 0 1 1) initB19 blk19.1 blk19.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl37 _, fl38 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block20_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1 1) (blkL blk20.1 0) (blkH blk20.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB20 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1.1 := by
    intro M hM
    dsimp only [initB20, initB20Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1 1) P39 N39 _ (fl39 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1 1) (SA 0 1 1 1) initB20 blk20.1 blk20.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl39 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block21_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1 1) (blkL blk21.1 0) (blkH blk21.1 0) ∧ tPair G M96 (sgn 2 1 1 1) (blkL blk21.1 1) (blkH blk21.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB21 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1.2 := by
    intro M hM
    dsimp only [initB21, initB21Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1 1) P40 N40 _ (fl40 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1 1) P41 N41 _ (fl41 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1 1) (sgn 2 1 1 1) (SA 1 1 1 1) (SA 2 1 1 1) initB21 blk21.1 blk21.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl40 _, fl41 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block22_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 2 1 1) (blkL blk22.1 0) (blkH blk22.1 0) ∧ tPair G M96 (sgn 0 3 1 1) (blkL blk22.1 1) (blkH blk22.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB22 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2).re.1, (((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2).im.1⟩ : Qi (ZMod M)) := by
    intro M hM
    dsimp only [initB22, initB22Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 2 1 1) P42 N42 _ (fl42 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 0 3 1 1) P43 N43 _ (fl43 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 0 2 1 1) (sgn 0 3 1 1) (SA 0 2 1 1) (SA 0 3 1 1) initB22 blk22.1 blk22.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl42 _, fl43 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block23_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 2 1 1) (g1 b23F0.1 0) (g2 b23F0.1 0) ∧ tPair G M96 (sgn 2 2 1 1) (g1 b23F0.1 1) (g2 b23F0.1 1) ∧ tPair G M96 (sgn 1 3 1 1) (g1 b23F0.1 2) (g2 b23F0.1 2) ∧ tPair G M96 (sgn 2 3 1 1) (g1 b23F0.1 3) (g2 b23F0.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (castW (fun x : ℕ => (x : ZMod M))) initB23 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2).re.2, (((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2).im.2⟩ : Qi (Qw (ZMod M))) := by
    intro M hM
    dsimp only [initB23, initB23Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 2 1 1) P44 N44 _ (fl44 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 2 1 1) P45 N45 _ (fl45 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 1 3 1 1) P46 N46 _ (fl46 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 2 3 1 1) P47 N47 _ (fl47 _)
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Qw (ZMod M))), z = castI (castW (fun x : ℕ => (x : ZMod M))) initB23 ^ k → z.re.re = sumK G k M (sgn 1 2 1 1) ∧ z.re.im = sumK G k M (sgn 2 2 1 1) ∧ z.im.re = sumK G k M (sgn 1 3 1 1) ∧ z.im.im = sumK G k M (sgn 2 3 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
    exact ⟨fl44 _, fl45 _, fl46 _, fl47 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (Qw (ZMod M))) (fun N => qiOps (qwOps (natOpsZ N))) (fun M => castI (castW (fun z : ℕ => (z : ZMod M)))) (fun N M hM => qiGood (qwGood (natGoodZ hM))) 4 get_Qi_Qw initB23 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b23GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Qw v1 i) (get_Qi_Qw v2 i) (get_Qi_Qw v3 i) (get_Qi_Qw v4 i) (get_Qi_Qw v5 i) (get_Qi_Qw v6 i) (get_Qi_Qw v7 i) := fun i hi => by dsimp only [b23GetLW]; rw [b23LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 2 1 1) (SA 1 2 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b23F0.2) (fHi 0 b23F0.2),
    mk (sgn 2 2 1 1) (SA 2 2 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b23F0.2) (fHi 1 b23F0.2),
    mk (sgn 1 3 1 1) (SA 1 3 1 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b23F0.2) (fHi 2 b23F0.2),
    mk (sgn 2 3 1 1) (SA 2 3 1 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b23F0.2) (fHi 3 b23F0.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 105) (hc : a.Coprime 105) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q105 lastLoV_q105))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q105 lastHiV_q105))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 105 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 105 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |O08DIntegerNode.psi 105 a x - (x : ℝ) / ((105 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 48 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (105 : ℕ).totient = 48 := by decide
  have habs : ∀ k < nodes, |((105 : ℕ).totient : ℤ) * shortLoGen 105 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((105 : ℕ).totient : ℤ) * shortHiGen 105 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 105 48 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((105 : ℕ).totient : ℤ) * shortLoGen 105 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 48 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((105 : ℕ).totient : ℤ) * shortHiGen 105 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 48 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((105 : ℕ).totient : ℤ) * shortLoGen 105 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((105 : ℕ).totient : ℤ) * shortHiGen 105 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, O08DScale17Boxes.Contains
      (boxWith 1 2 105 19 4 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 105 B0 logBin a (4 * (start + k))) (shortHiGen 105 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 105 : ℝ) * O08DIntegerNode.psi 105 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 105) (E := 19) (E0 := 4) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 105 B0 a _).1, (shortBox16_eq 105 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q105
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 105) (E := 19) (E0 := 4) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q105 {a x : ℕ} (ha : a < 105) (hc : a.Coprime 105) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi 105 a x - (x : ℝ) / ((105 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |O08DIntegerNode.psi 105 a x - (x : ℝ) / ((105 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2⟩ := block1_sound hM96
  have hb3 := block2_sound hM96
  obtain ⟨hb4, hb5⟩ := block3_sound hM96
  obtain ⟨hb6, hb7⟩ := block4_sound hM96
  obtain ⟨hb8, hb9, hb10, hb11⟩ := block5_sound hM96
  have hb12 := block6_sound hM96
  obtain ⟨hb13, hb14⟩ := block7_sound hM96
  have hb15 := block8_sound hM96
  obtain ⟨hb16, hb17⟩ := block9_sound hM96
  obtain ⟨hb18, hb19⟩ := block10_sound hM96
  obtain ⟨hb20, hb21, hb22, hb23⟩ := block11_sound hM96
  have hb24 := block12_sound hM96
  obtain ⟨hb25, hb26⟩ := block13_sound hM96
  have hb27 := block14_sound hM96
  obtain ⟨hb28, hb29⟩ := block15_sound hM96
  obtain ⟨hb30, hb31⟩ := block16_sound hM96
  obtain ⟨hb32, hb33, hb34, hb35⟩ := block17_sound hM96
  have hb36 := block18_sound hM96
  obtain ⟨hb37, hb38⟩ := block19_sound hM96
  have hb39 := block20_sound hM96
  obtain ⟨hb40, hb41⟩ := block21_sound hM96
  obtain ⟨hb42, hb43⟩ := block22_sound hM96
  obtain ⟨hb44, hb45, hb46, hb47⟩ := block23_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 l44 l45 l46 l47 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 : ℕ),
      tPair G M96 (sgn 0 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0 0) l1 h1 → tPair G M96 (sgn 2 0 0 0) l2 h2 → tPair G M96 (sgn 0 1 0 0) l3 h3 → tPair G M96 (sgn 1 1 0 0) l4 h4 → tPair G M96 (sgn 2 1 0 0) l5 h5 → tPair G M96 (sgn 0 2 0 0) l6 h6 → tPair G M96 (sgn 0 3 0 0) l7 h7 → tPair G M96 (sgn 1 2 0 0) l8 h8 → tPair G M96 (sgn 2 2 0 0) l9 h9 → tPair G M96 (sgn 1 3 0 0) l10 h10 → tPair G M96 (sgn 2 3 0 0) l11 h11 → tPair G M96 (sgn 0 0 1 0) l12 h12 → tPair G M96 (sgn 1 0 1 0) l13 h13 → tPair G M96 (sgn 2 0 1 0) l14 h14 → tPair G M96 (sgn 0 1 1 0) l15 h15 → tPair G M96 (sgn 1 1 1 0) l16 h16 → tPair G M96 (sgn 2 1 1 0) l17 h17 → tPair G M96 (sgn 0 2 1 0) l18 h18 → tPair G M96 (sgn 0 3 1 0) l19 h19 → tPair G M96 (sgn 1 2 1 0) l20 h20 → tPair G M96 (sgn 2 2 1 0) l21 h21 → tPair G M96 (sgn 1 3 1 0) l22 h22 → tPair G M96 (sgn 2 3 1 0) l23 h23 → tPair G M96 (sgn 0 0 0 1) l24 h24 → tPair G M96 (sgn 1 0 0 1) l25 h25 → tPair G M96 (sgn 2 0 0 1) l26 h26 → tPair G M96 (sgn 0 1 0 1) l27 h27 → tPair G M96 (sgn 1 1 0 1) l28 h28 → tPair G M96 (sgn 2 1 0 1) l29 h29 → tPair G M96 (sgn 0 2 0 1) l30 h30 → tPair G M96 (sgn 0 3 0 1) l31 h31 → tPair G M96 (sgn 1 2 0 1) l32 h32 → tPair G M96 (sgn 2 2 0 1) l33 h33 → tPair G M96 (sgn 1 3 0 1) l34 h34 → tPair G M96 (sgn 2 3 0 1) l35 h35 → tPair G M96 (sgn 0 0 1 1) l36 h36 → tPair G M96 (sgn 1 0 1 1) l37 h37 → tPair G M96 (sgn 2 0 1 1) l38 h38 → tPair G M96 (sgn 0 1 1 1) l39 h39 → tPair G M96 (sgn 1 1 1 1) l40 h40 → tPair G M96 (sgn 2 1 1 1) l41 h41 → tPair G M96 (sgn 0 2 1 1) l42 h42 → tPair G M96 (sgn 0 3 1 1) l43 h43 → tPair G M96 (sgn 1 2 1 1) l44 h44 → tPair G M96 (sgn 2 2 1 1) l45 h45 → tPair G M96 (sgn 1 3 1 1) l46 h46 → tPair G M96 (sgn 2 3 1 1) l47 h47 →
      checkAll (buildLinTabS loLineW_q105 lastLoV_q105) (buildLinTabS hiLineW_q105 lastHiV_q105) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ = true →
      |O08DIntegerNode.psi 105 a x - (x : ℝ) / ((105 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 l44 l45 l46 l47 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 105 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 105 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ hM96 ha hc hx10 hx11 linSpec_q105.1 linSpec_q105.2.1 rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm)))) (Prod.ext (Prod.ext ((a3.1.trans (fl3 uL).symm)) (QuadraticAlgebra.ext ((a4.1.trans (fl4 uL).symm)) ((a5.1.trans (fl5 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a6.1.trans (fl6 uL).symm)) (QuadraticAlgebra.ext ((a8.1.trans (fl8 uL).symm)) ((a9.1.trans (fl9 uL).symm)))) (Prod.ext ((a7.1.trans (fl7 uL).symm)) (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))))))) (Prod.ext (Prod.ext ((a12.1.trans (fl12 uL).symm)) (QuadraticAlgebra.ext ((a13.1.trans (fl13 uL).symm)) ((a14.1.trans (fl14 uL).symm)))) (Prod.ext (Prod.ext ((a15.1.trans (fl15 uL).symm)) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (QuadraticAlgebra.ext ((a20.1.trans (fl20 uL).symm)) ((a21.1.trans (fl21 uL).symm)))) (Prod.ext ((a19.1.trans (fl19 uL).symm)) (QuadraticAlgebra.ext ((a22.1.trans (fl22 uL).symm)) ((a23.1.trans (fl23 uL).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a24.1.trans (fl24 uL).symm)) (QuadraticAlgebra.ext ((a25.1.trans (fl25 uL).symm)) ((a26.1.trans (fl26 uL).symm)))) (Prod.ext (Prod.ext ((a27.1.trans (fl27 uL).symm)) (QuadraticAlgebra.ext ((a28.1.trans (fl28 uL).symm)) ((a29.1.trans (fl29 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a30.1.trans (fl30 uL).symm)) (QuadraticAlgebra.ext ((a32.1.trans (fl32 uL).symm)) ((a33.1.trans (fl33 uL).symm)))) (Prod.ext ((a31.1.trans (fl31 uL).symm)) (QuadraticAlgebra.ext ((a34.1.trans (fl34 uL).symm)) ((a35.1.trans (fl35 uL).symm))))))) (Prod.ext (Prod.ext ((a36.1.trans (fl36 uL).symm)) (QuadraticAlgebra.ext ((a37.1.trans (fl37 uL).symm)) ((a38.1.trans (fl38 uL).symm)))) (Prod.ext (Prod.ext ((a39.1.trans (fl39 uL).symm)) (QuadraticAlgebra.ext ((a40.1.trans (fl40 uL).symm)) ((a41.1.trans (fl41 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a42.1.trans (fl42 uL).symm)) (QuadraticAlgebra.ext ((a44.1.trans (fl44 uL).symm)) ((a45.1.trans (fl45 uL).symm)))) (Prod.ext ((a43.1.trans (fl43 uL).symm)) (QuadraticAlgebra.ext ((a46.1.trans (fl46 uL).symm)) ((a47.1.trans (fl47 uL).symm))))))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm)))) (Prod.ext (Prod.ext ((a3.2.trans (fl3 uH).symm)) (QuadraticAlgebra.ext ((a4.2.trans (fl4 uH).symm)) ((a5.2.trans (fl5 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a6.2.trans (fl6 uH).symm)) (QuadraticAlgebra.ext ((a8.2.trans (fl8 uH).symm)) ((a9.2.trans (fl9 uH).symm)))) (Prod.ext ((a7.2.trans (fl7 uH).symm)) (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))))))) (Prod.ext (Prod.ext ((a12.2.trans (fl12 uH).symm)) (QuadraticAlgebra.ext ((a13.2.trans (fl13 uH).symm)) ((a14.2.trans (fl14 uH).symm)))) (Prod.ext (Prod.ext ((a15.2.trans (fl15 uH).symm)) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (QuadraticAlgebra.ext ((a20.2.trans (fl20 uH).symm)) ((a21.2.trans (fl21 uH).symm)))) (Prod.ext ((a19.2.trans (fl19 uH).symm)) (QuadraticAlgebra.ext ((a22.2.trans (fl22 uH).symm)) ((a23.2.trans (fl23 uH).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a24.2.trans (fl24 uH).symm)) (QuadraticAlgebra.ext ((a25.2.trans (fl25 uH).symm)) ((a26.2.trans (fl26 uH).symm)))) (Prod.ext (Prod.ext ((a27.2.trans (fl27 uH).symm)) (QuadraticAlgebra.ext ((a28.2.trans (fl28 uH).symm)) ((a29.2.trans (fl29 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a30.2.trans (fl30 uH).symm)) (QuadraticAlgebra.ext ((a32.2.trans (fl32 uH).symm)) ((a33.2.trans (fl33 uH).symm)))) (Prod.ext ((a31.2.trans (fl31 uH).symm)) (QuadraticAlgebra.ext ((a34.2.trans (fl34 uH).symm)) ((a35.2.trans (fl35 uH).symm))))))) (Prod.ext (Prod.ext ((a36.2.trans (fl36 uH).symm)) (QuadraticAlgebra.ext ((a37.2.trans (fl37 uH).symm)) ((a38.2.trans (fl38 uH).symm)))) (Prod.ext (Prod.ext ((a39.2.trans (fl39 uH).symm)) (QuadraticAlgebra.ext ((a40.2.trans (fl40 uH).symm)) ((a41.2.trans (fl41 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a42.2.trans (fl42 uH).symm)) (QuadraticAlgebra.ext ((a44.2.trans (fl44 uH).symm)) ((a45.2.trans (fl45 uH).symm)))) (Prod.ext ((a43.2.trans (fl43 uH).symm)) (QuadraticAlgebra.ext ((a46.2.trans (fl46 uH).symm)) ((a47.2.trans (fl47 uH).symm))))))))) hchk
  exact hwrap (blkL blk0.1 0) (blkL blk1.1 0) (blkL blk1.1 1) (blkL blk2.1 0) (blkL blk3.1 0) (blkL blk3.1 1) (blkL blk4.1 0) (blkL blk4.1 1) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (blkL blk6.1 0) (blkL blk7.1 0) (blkL blk7.1 1) (blkL blk8.1 0) (blkL blk9.1 0) (blkL blk9.1 1) (blkL blk10.1 0) (blkL blk10.1 1) (g1 b11F0.1 0) (g1 b11F0.1 1) (g1 b11F0.1 2) (g1 b11F0.1 3) (blkL blk12.1 0) (blkL blk13.1 0) (blkL blk13.1 1) (blkL blk14.1 0) (blkL blk15.1 0) (blkL blk15.1 1) (blkL blk16.1 0) (blkL blk16.1 1) (g1 b17F0.1 0) (g1 b17F0.1 1) (g1 b17F0.1 2) (g1 b17F0.1 3) (blkL blk18.1 0) (blkL blk19.1 0) (blkL blk19.1 1) (blkL blk20.1 0) (blkL blk21.1 0) (blkL blk21.1 1) (blkL blk22.1 0) (blkL blk22.1 1) (g1 b23F0.1 0) (g1 b23F0.1 1) (g1 b23F0.1 2) (g1 b23F0.1 3) (blkH blk0.1 0) (blkH blk1.1 0) (blkH blk1.1 1) (blkH blk2.1 0) (blkH blk3.1 0) (blkH blk3.1 1) (blkH blk4.1 0) (blkH blk4.1 1) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (blkH blk6.1 0) (blkH blk7.1 0) (blkH blk7.1 1) (blkH blk8.1 0) (blkH blk9.1 0) (blkH blk9.1 1) (blkH blk10.1 0) (blkH blk10.1 1) (g2 b11F0.1 0) (g2 b11F0.1 1) (g2 b11F0.1 2) (g2 b11F0.1 3) (blkH blk12.1 0) (blkH blk13.1 0) (blkH blk13.1 1) (blkH blk14.1 0) (blkH blk15.1 0) (blkH blk15.1 1) (blkH blk16.1 0) (blkH blk16.1 1) (g2 b17F0.1 0) (g2 b17F0.1 1) (g2 b17F0.1 2) (g2 b17F0.1 3) (blkH blk18.1 0) (blkH blk19.1 0) (blkH blk19.1 1) (blkH blk20.1 0) (blkH blk21.1 0) (blkH blk21.1 1) (blkH blk22.1 0) (blkH blk22.1 1) (g2 b23F0.1 0) (g2 b23F0.1 1) (g2 b23F0.1 2) (g2 b23F0.1 3) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hb36 hb37 hb38 hb39 hb40 hb41 hb42 hb43 hb44 hb45 hb46 hb47 hv


end Q105
end
end O08DMod105
