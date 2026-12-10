import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Values95
namespace O08DMod95
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q95
def initB9Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P36) (sumL r N36)
noncomputable def initB9 : ℕ := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB10Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P37) (sumL r N37), sb (24 * len 2) (sumL r P38) (sumL r N38))
noncomputable def initB10 : (ℕ × ℕ) := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB11Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P39) (sumL r N39), sb (24 * len 2) (sumL r P40) (sumL r N40)), (sb (24 * len 2) (sumL r P41) (sumL r N41), sb (24 * len 2) (sumL r P42) (sumL r N42)), (sb (24 * len 2) (sumL r P43) (sumL r N43), sb (24 * len 2) (sumL r P44) (sumL r N44)))
noncomputable def initB11 : X6C ℕ := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB11 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB11 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b11GetLW (i : ℕ) : LeafWin := b11LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11F0 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11F1 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB12Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P45) (sumL r N45)
noncomputable def initB12 : ℕ := initB12Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk12 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB13Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P46) (sumL r N46), sb (24 * len 2) (sumL r P47) (sumL r N47))
noncomputable def initB13 : (ℕ × ℕ) := initB13Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk13 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB14Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P48) (sumL r N48), sb (24 * len 2) (sumL r P49) (sumL r N49)), (sb (24 * len 2) (sumL r P50) (sumL r N50), sb (24 * len 2) (sumL r P51) (sumL r N51)), (sb (24 * len 2) (sumL r P52) (sumL r N52), sb (24 * len 2) (sumL r P53) (sumL r N53)))
noncomputable def initB14 : X6C ℕ := initB14Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB14 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB14 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b14GetLW (i : ℕ) : LeafWin := b14LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14F0 : { r : List (ℕ × ℕ) // r = finChunk b14GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b14GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14F1 : { r : List (ℕ × ℕ) // r = finChunk b14GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b14GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB15Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P54) (sumL r N54), sb (24 * len 2) (sumL r P55) (sumL r N55))
noncomputable def initB15 : (ℕ × ℕ) := initB15Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk15 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB16Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P56) (sumL r N56), sb (24 * len 2) (sumL r P57) (sumL r N57)), (sb (24 * len 2) (sumL r P58) (sumL r N58), sb (24 * len 2) (sumL r P59) (sumL r N59)))
noncomputable def initB16 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB16Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB16 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB16 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b16GetLW (i : ℕ) : LeafWin := b16LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16F0 : { r : List (ℕ × ℕ) // r = finChunk b16GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b16GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB17Fn (r : ℕ → ℕ) : (X6C ℕ × X6C ℕ) := (((sb (24 * len 2) (sumL r P60) (sumL r N60), sb (24 * len 2) (sumL r P61) (sumL r N61)), (sb (24 * len 2) (sumL r P62) (sumL r N62), sb (24 * len 2) (sumL r P63) (sumL r N63)), (sb (24 * len 2) (sumL r P64) (sumL r N64), sb (24 * len 2) (sumL r P65) (sumL r N65))), ((sb (24 * len 2) (sumL r P66) (sumL r N66), sb (24 * len 2) (sumL r P67) (sumL r N67)), (sb (24 * len 2) (sumL r P68) (sumL r N68), sb (24 * len 2) (sumL r P69) (sumL r N69)), (sb (24 * len 2) (sumL r P70) (sumL r N70), sb (24 * len 2) (sumL r P71) (sumL r N71))))
noncomputable def initB17 : (X6C ℕ × X6C ℕ) := initB17Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17S1 : { r : List (ℕ × ℕ) // r = runS1 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB17 } := by refine ⟨?v, haveI _x : ?v = runS1 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB17 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17S2 : { r : (X6C ℕ × X6C ℕ) × List LevelWin // r = runS2 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB17 } := by refine ⟨?v, haveI _x : ?v = runS2 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB17 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17S3 : { r : (X6C ℕ × X6C ℕ) × List LevelWin // r = runS3 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB17 b17S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runS3 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 initB17 b17S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17S47 : { r : List LeafWinB // r = runS47 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 (b17S2.1.1) (b17S3.1.1) } := by refine ⟨?v, haveI _x : ?v = runS47 (fun N => qiOps (q9Ops (natOpsZ N))) 12 get_Qi_Cyc9 (b17S2.1.1) (b17S3.1.1) := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b17GetLW (i : ℕ) : LeafWin := mergeSplit3 (b17S1.1.getD i (0, 0)) (b17S2.1.2.getD i zeroL1) (b17S3.1.2.getD i zeroL1) (b17S47.1.getD i dLWB)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17F0 : { r : List (ℕ × ℕ) // r = finChunk b17GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b17GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17F1 : { r : List (ℕ × ℕ) // r = finChunk b17GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b17GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17F2 : { r : List (ℕ × ℕ) // r = finChunk b17GetLW 8 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b17GetLW 8 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel


end Q95
end
end O08DMod95

namespace O08DMod95
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q95
private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q95 lastLoV_q95) fun loTab =>
  bindZ (buildLinTabS hiLineW_q95 lastHiV_q95) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (blkL blk1.1 0), (blkL blk1.1 1), (g1 b2F0.1 0), (g1 b2F0.1 1), (g1 b2F0.1 2), (g1 b2F0.1 3), (g1 b2F1.1 0), (g1 b2F1.1 1), (blkL blk3.1 0), (blkL blk4.1 0), (blkL blk4.1 1), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (g1 b5F1.1 0), (g1 b5F1.1 1), (blkL blk6.1 0), (blkL blk6.1 1), (g1 b7F0.1 0), (g1 b7F0.1 1), (g1 b7F0.1 2), (g1 b7F0.1 3), (g1 b8F0.1 0), (g1 b8F0.1 1), (g1 b8F0.1 2), (g1 b8F0.1 3), (g1 b8F1.1 0), (g1 b8F1.1 1), (g1 b8F1.1 2), (g1 b8F1.1 3), (g1 b8F2.1 0), (g1 b8F2.1 1), (g1 b8F2.1 2), (g1 b8F2.1 3), (blkL blk9.1 0), (blkL blk10.1 0), (blkL blk10.1 1), (g1 b11F0.1 0), (g1 b11F0.1 1), (g1 b11F0.1 2), (g1 b11F0.1 3), (g1 b11F1.1 0), (g1 b11F1.1 1), (blkL blk12.1 0), (blkL blk13.1 0), (blkL blk13.1 1), (g1 b14F0.1 0), (g1 b14F0.1 1), (g1 b14F0.1 2), (g1 b14F0.1 3), (g1 b14F1.1 0), (g1 b14F1.1 1), (blkL blk15.1 0), (blkL blk15.1 1), (g1 b16F0.1 0), (g1 b16F0.1 1), (g1 b16F0.1 2), (g1 b16F0.1 3), (g1 b17F0.1 0), (g1 b17F0.1 1), (g1 b17F0.1 2), (g1 b17F0.1 3), (g1 b17F1.1 0), (g1 b17F1.1 1), (g1 b17F1.1 2), (g1 b17F1.1 3), (g1 b17F2.1 0), (g1 b17F2.1 1), (g1 b17F2.1 2), (g1 b17F2.1 3)⟩ ⟨(blkH blk0.1 0), (blkH blk1.1 0), (blkH blk1.1 1), (g2 b2F0.1 0), (g2 b2F0.1 1), (g2 b2F0.1 2), (g2 b2F0.1 3), (g2 b2F1.1 0), (g2 b2F1.1 1), (blkH blk3.1 0), (blkH blk4.1 0), (blkH blk4.1 1), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (g2 b5F1.1 0), (g2 b5F1.1 1), (blkH blk6.1 0), (blkH blk6.1 1), (g2 b7F0.1 0), (g2 b7F0.1 1), (g2 b7F0.1 2), (g2 b7F0.1 3), (g2 b8F0.1 0), (g2 b8F0.1 1), (g2 b8F0.1 2), (g2 b8F0.1 3), (g2 b8F1.1 0), (g2 b8F1.1 1), (g2 b8F1.1 2), (g2 b8F1.1 3), (g2 b8F2.1 0), (g2 b8F2.1 1), (g2 b8F2.1 2), (g2 b8F2.1 3), (blkH blk9.1 0), (blkH blk10.1 0), (blkH blk10.1 1), (g2 b11F0.1 0), (g2 b11F0.1 1), (g2 b11F0.1 2), (g2 b11F0.1 3), (g2 b11F1.1 0), (g2 b11F1.1 1), (blkH blk12.1 0), (blkH blk13.1 0), (blkH blk13.1 1), (g2 b14F0.1 0), (g2 b14F0.1 1), (g2 b14F0.1 2), (g2 b14F0.1 3), (g2 b14F1.1 0), (g2 b14F1.1 1), (blkH blk15.1 0), (blkH blk15.1 1), (g2 b16F0.1 0), (g2 b16F0.1 1), (g2 b16F0.1 2), (g2 b16F0.1 3), (g2 b17F0.1 0), (g2 b17F0.1 1), (g2 b17F0.1 2), (g2 b17F0.1 3), (g2 b17F1.1 0), (g2 b17F1.1 1), (g2 b17F1.1 2), (g2 b17F1.1 3), (g2 b17F2.1 0), (g2 b17F2.1 1), (g2 b17F2.1 2), (g2 b17F2.1 3)⟩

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
    tPair G M96 (sgn 1 0 0) (blkL blk1.1 0) (blkH blk1.1 0) ∧ tPair G M96 (sgn 2 0 0) (blkL blk1.1 1) (blkH blk1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB1 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.1 := by
    intro M hM
    dsimp only [initB1, initB1Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0) P1 N1 _ (fl1 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0) P2 N2 _ (fl2 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 0) (sgn 2 0 0) (SA 1 0 0) (SA 2 0 0) initB1 blk1.1 blk1.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl1 _, fl2 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 0 0) (g1 b2F0.1 0) (g2 b2F0.1 0) ∧ tPair G M96 (sgn 4 0 0) (g1 b2F0.1 1) (g2 b2F0.1 1) ∧ tPair G M96 (sgn 5 0 0) (g1 b2F0.1 2) (g2 b2F0.1 2) ∧ tPair G M96 (sgn 6 0 0) (g1 b2F0.1 3) (g2 b2F0.1 3) ∧ tPair G M96 (sgn 7 0 0) (g1 b2F1.1 0) (g2 b2F1.1 0) ∧ tPair G M96 (sgn 8 0 0) (g1 b2F1.1 1) (g2 b2F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB2 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 0 0) P3 N3 _ (fl3 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 0 0) P4 N4 _ (fl4 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 0 0) P5 N5 _ (fl5 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 0 0) P6 N6 _ (fl6 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 0 0) P7 N7 _ (fl7 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 0 0) P8 N8 _ (fl8 _)
    exact CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc9 (ZMod M)), z = cast9 (fun x : ℕ => (x : ZMod M)) initB2 ^ k → z.c0.re = sumK G k M (sgn 3 0 0) ∧ z.c0.im = sumK G k M (sgn 4 0 0) ∧ z.c1.re = sumK G k M (sgn 5 0 0) ∧ z.c1.im = sumK G k M (sgn 6 0 0) ∧ z.c2.re = sumK G k M (sgn 7 0 0) ∧ z.c2.im = sumK G k M (sgn 8 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl3 _, fl4 _, fl5 _, fl6 _, fl7 _, fl8 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc9 (ZMod M)) (fun N => q9Ops (natOpsZ N)) (fun M => cast9 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q9Good (natGoodZ hM)) 6 get_Cyc9 initB2 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 6, b2GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc9 v1 i) (get_Cyc9 v2 i) (get_Cyc9 v3 i) (get_Cyc9 v4 i) (get_Cyc9 v5 i) (get_Cyc9 v6 i) (get_Cyc9 v7 i) := fun i hi => by dsimp only [b2GetLW]; rw [b2LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 0 0) (SA 3 0 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b2F0.2) (fHi 0 b2F0.2),
    mk (sgn 4 0 0) (SA 4 0 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b2F0.2) (fHi 1 b2F0.2),
    mk (sgn 5 0 0) (SA 5 0 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b2F0.2) (fHi 2 b2F0.2),
    mk (sgn 6 0 0) (SA 6 0 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b2F0.2) (fHi 3 b2F0.2),
    mk (sgn 7 0 0) (SA 7 0 0) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b2F1.2) (fHi 0 b2F1.2),
    mk (sgn 8 0 0) (SA 8 0 0) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b2F1.2) (fHi 1 b2F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) (blkL blk3.1 0) (blkH blk3.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB3 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.1 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P9 N9 _ (fl9 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB3 blk3.1 blk3.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl9 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (blkL blk4.1 0) (blkH blk4.1 0) ∧ tPair G M96 (sgn 2 1 0) (blkL blk4.1 1) (blkH blk4.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB4 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.2.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P10 N10 _ (fl10 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P11 N11 _ (fl11 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 0) (sgn 2 1 0) (SA 1 1 0) (SA 2 1 0) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl10 _, fl11 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 1 0) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 4 1 0) (g1 b5F0.1 1) (g2 b5F0.1 1) ∧ tPair G M96 (sgn 5 1 0) (g1 b5F0.1 2) (g2 b5F0.1 2) ∧ tPair G M96 (sgn 6 1 0) (g1 b5F0.1 3) (g2 b5F0.1 3) ∧ tPair G M96 (sgn 7 1 0) (g1 b5F1.1 0) (g2 b5F1.1 0) ∧ tPair G M96 (sgn 8 1 0) (g1 b5F1.1 1) (g2 b5F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.2.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 1 0) P12 N12 _ (fl12 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 1 0) P13 N13 _ (fl13 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 1 0) P14 N14 _ (fl14 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 1 0) P15 N15 _ (fl15 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 1 0) P16 N16 _ (fl16 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 1 0) P17 N17 _ (fl17 _)
    exact CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc9 (ZMod M)), z = cast9 (fun x : ℕ => (x : ZMod M)) initB5 ^ k → z.c0.re = sumK G k M (sgn 3 1 0) ∧ z.c0.im = sumK G k M (sgn 4 1 0) ∧ z.c1.re = sumK G k M (sgn 5 1 0) ∧ z.c1.im = sumK G k M (sgn 6 1 0) ∧ z.c2.re = sumK G k M (sgn 7 1 0) ∧ z.c2.im = sumK G k M (sgn 8 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl12 _, fl13 _, fl14 _, fl15 _, fl16 _, fl17 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc9 (ZMod M)) (fun N => q9Ops (natOpsZ N)) (fun M => cast9 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q9Good (natGoodZ hM)) 6 get_Cyc9 initB5 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 6, b5GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc9 v1 i) (get_Cyc9 v2 i) (get_Cyc9 v3 i) (get_Cyc9 v4 i) (get_Cyc9 v5 i) (get_Cyc9 v6 i) (get_Cyc9 v7 i) := fun i hi => by dsimp only [b5GetLW]; rw [b5LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 1 0) (SA 3 1 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mk (sgn 4 1 0) (SA 4 1 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b5F0.2) (fHi 1 b5F0.2),
    mk (sgn 5 1 0) (SA 5 1 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b5F0.2) (fHi 2 b5F0.2),
    mk (sgn 6 1 0) (SA 6 1 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b5F0.2) (fHi 3 b5F0.2),
    mk (sgn 7 1 0) (SA 7 1 0) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b5F1.2) (fHi 0 b5F1.2),
    mk (sgn 8 1 0) (SA 8 1 0) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b5F1.2) (fHi 1 b5F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 2 0) (blkL blk6.1 0) (blkH blk6.1 0) ∧ tPair G M96 (sgn 0 3 0) (blkL blk6.1 1) (blkH blk6.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB6 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.2.2).re.1, (((tfQ (ZMod M)).fwd (R1 M)).1.2.2).im.1⟩ : Qi (ZMod M)) := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 2 0) P18 N18 _ (fl18 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 0 3 0) P19 N19 _ (fl19 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 0 2 0) (sgn 0 3 0) (SA 0 2 0) (SA 0 3 0) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl18 _, fl19 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 2 0) (g1 b7F0.1 0) (g2 b7F0.1 0) ∧ tPair G M96 (sgn 2 2 0) (g1 b7F0.1 1) (g2 b7F0.1 1) ∧ tPair G M96 (sgn 1 3 0) (g1 b7F0.1 2) (g2 b7F0.1 2) ∧ tPair G M96 (sgn 2 3 0) (g1 b7F0.1 3) (g2 b7F0.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (castW (fun x : ℕ => (x : ZMod M))) initB7 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.2.2).re.2.1, (((tfQ (ZMod M)).fwd (R1 M)).1.2.2).im.2.1⟩ : Qi (Qw (ZMod M))) := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 2 0) P20 N20 _ (fl20 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 2 0) P21 N21 _ (fl21 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 1 3 0) P22 N22 _ (fl22 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 2 3 0) P23 N23 _ (fl23 _)
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Qw (ZMod M))), z = castI (castW (fun x : ℕ => (x : ZMod M))) initB7 ^ k → z.re.re = sumK G k M (sgn 1 2 0) ∧ z.re.im = sumK G k M (sgn 2 2 0) ∧ z.im.re = sumK G k M (sgn 1 3 0) ∧ z.im.im = sumK G k M (sgn 2 3 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← qi_snd_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl20 _, fl21 _, fl22 _, fl23 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (Qw (ZMod M))) (fun N => qiOps (qwOps (natOpsZ N))) (fun M => castI (castW (fun z : ℕ => (z : ZMod M)))) (fun N M hM => qiGood (qwGood (natGoodZ hM))) 4 get_Qi_Qw initB7 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b7GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Qw v1 i) (get_Qi_Qw v2 i) (get_Qi_Qw v3 i) (get_Qi_Qw v4 i) (get_Qi_Qw v5 i) (get_Qi_Qw v6 i) (get_Qi_Qw v7 i) := fun i hi => by dsimp only [b7GetLW]; rw [b7LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 2 0) (SA 1 2 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b7F0.2) (fHi 0 b7F0.2),
    mk (sgn 2 2 0) (SA 2 2 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b7F0.2) (fHi 1 b7F0.2),
    mk (sgn 1 3 0) (SA 1 3 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b7F0.2) (fHi 2 b7F0.2),
    mk (sgn 2 3 0) (SA 2 3 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b7F0.2) (fHi 3 b7F0.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 2 0) (g1 b8F0.1 0) (g2 b8F0.1 0) ∧ tPair G M96 (sgn 4 2 0) (g1 b8F0.1 1) (g2 b8F0.1 1) ∧ tPair G M96 (sgn 5 2 0) (g1 b8F0.1 2) (g2 b8F0.1 2) ∧ tPair G M96 (sgn 6 2 0) (g1 b8F0.1 3) (g2 b8F0.1 3) ∧ tPair G M96 (sgn 7 2 0) (g1 b8F1.1 0) (g2 b8F1.1 0) ∧ tPair G M96 (sgn 8 2 0) (g1 b8F1.1 1) (g2 b8F1.1 1) ∧ tPair G M96 (sgn 3 3 0) (g1 b8F1.1 2) (g2 b8F1.1 2) ∧ tPair G M96 (sgn 4 3 0) (g1 b8F1.1 3) (g2 b8F1.1 3) ∧ tPair G M96 (sgn 5 3 0) (g1 b8F2.1 0) (g2 b8F2.1 0) ∧ tPair G M96 (sgn 6 3 0) (g1 b8F2.1 1) (g2 b8F2.1 1) ∧ tPair G M96 (sgn 7 3 0) (g1 b8F2.1 2) (g2 b8F2.1 2) ∧ tPair G M96 (sgn 8 3 0) (g1 b8F2.1 3) (g2 b8F2.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (cast9 (fun x : ℕ => (x : ZMod M))) initB8 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).1.2.2).re.2.2, (((tfQ (ZMod M)).fwd (R1 M)).1.2.2).im.2.2⟩ : Qi (Cyc9 (ZMod M))) := by
    intro M hM
    dsimp only [initB8, initB8Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 2 0) P24 N24 _ (fl24 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 2 0) P25 N25 _ (fl25 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 2 0) P26 N26 _ (fl26 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 2 0) P27 N27 _ (fl27 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 2 0) P28 N28 _ (fl28 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 2 0) P29 N29 _ (fl29 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 3 3 0) P30 N30 _ (fl30 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 4 3 0) P31 N31 _ (fl31 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 5 3 0) P32 N32 _ (fl32 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 6 3 0) P33 N33 _ (fl33 _)
    have c10 := sb_sumL_eq hM (hre_M M) (sgn 7 3 0) P34 N34 _ (fl34 _)
    have c11 := sb_sumL_eq hM (hre_M M) (sgn 8 3 0) P35 N35 _ (fl35 _)
    exact QuadraticAlgebra.ext (CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)) (CubicAlgebra.ext (QuadraticAlgebra.ext c6 c7) (QuadraticAlgebra.ext c8 c9) (QuadraticAlgebra.ext c10 c11))
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Cyc9 (ZMod M))), z = castI (cast9 (fun x : ℕ => (x : ZMod M))) initB8 ^ k → z.re.c0.re = sumK G k M (sgn 3 2 0) ∧ z.re.c0.im = sumK G k M (sgn 4 2 0) ∧ z.re.c1.re = sumK G k M (sgn 5 2 0) ∧ z.re.c1.im = sumK G k M (sgn 6 2 0) ∧ z.re.c2.re = sumK G k M (sgn 7 2 0) ∧ z.re.c2.im = sumK G k M (sgn 8 2 0) ∧ z.im.c0.re = sumK G k M (sgn 3 3 0) ∧ z.im.c0.im = sumK G k M (sgn 4 3 0) ∧ z.im.c1.re = sumK G k M (sgn 5 3 0) ∧ z.im.c1.im = sumK G k M (sgn 6 3 0) ∧ z.im.c2.re = sumK G k M (sgn 7 3 0) ∧ z.im.c2.im = sumK G k M (sgn 8 3 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← qi_snd_snd_pow _ k, ← htf]; dsimp only
    exact ⟨fl24 _, fl25 _, fl26 _, fl27 _, fl28 _, fl29 _, fl30 _, fl31 _, fl32 _, fl33 _, fl34 _, fl35 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨s1, hs1v, hs1⟩ := val_eq b8S1; unfold runS1 at hs1; simp only [bindZ_eq] at hs1
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB8 hM1 _
  rw [he1, shl23_eq] at hs1
  obtain ⟨s2, hs2v, hs2⟩ := val_eq b8S2; unfold runS2 at hs2; simp only [bindZ_eq] at hs2
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits dec7_lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB8 hM2 _
  rw [he2, shl23_eq] at hs2
  have ht2eq : b8S2.1.1 = t2_3 := (congrArg Prod.fst hs2v).trans (congrArg Prod.fst hs2)
  have hl2 : ∀ i < 12, b8S2.1.2.getD i zeroL1 = exK mW_ext mR_ext (bV 2) 2 (get_Qi_Cyc9 v2 i) := fun i hi => by rw [congrArg Prod.snd hs2v, congrArg Prod.snd hs2, mkList_getD _ 0 12 _ i hi, Nat.zero_add]
  obtain ⟨s3, hs3v, hs3⟩ := val_eq b8S3; unfold runS3 at hs3; simp only [bindZ_eq] at hs3; rw [ht2eq] at hs3
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits dec7_lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB8 t2_3 ht2 hM3 _
  rw [he3, shl23_eq] at hs3
  have ht3eq : b8S3.1.1 = t3_5 := (congrArg Prod.fst hs3v).trans (congrArg Prod.fst hs3)
  have hl3 : ∀ i < 12, b8S3.1.2.getD i zeroL1 = exK mW_ext mR_ext (bV 3) 3 (get_Qi_Cyc9 v3 i) := fun i hi => by rw [congrArg Prod.snd hs3v, congrArg Prod.snd hs3, mkList_getD _ 0 12 _ i hi, Nat.zero_add]
  obtain ⟨s47, hs47v, hs47⟩ := val_eq b8S47; unfold runS47 at hs47; simp only [bindZ_eq] at hs47; rw [ht3eq, ht2eq] at hs47
  obtain ⟨v4, v5, v6, v7, hc4, hc5, hc6, hc7, he47⟩ := chain7B3_ex_poly (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits dec7_lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB8 t2_3 t3_5 ht2 ht3 hM4 hM5 hM6 hM7
  rw [he47, ones_shiftRight (by decide : len 5 ≤ len 4), ones_shiftRight (by decide : len 6 ≤ len 4), ones_shiftRight (by decide : len 7 ≤ len 4), shl23_eq] at hs47
  have hlw : ∀ i < 12, b8GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Cyc9 v1 i) (get_Qi_Cyc9 v2 i) (get_Qi_Cyc9 v3 i) (get_Qi_Cyc9 v4 i) (get_Qi_Cyc9 v5 i) (get_Qi_Cyc9 v6 i) (get_Qi_Cyc9 v7 i) := fun i hi => by
    dsimp only [b8GetLW]; rw [hs1v, hs1, hl2 i hi, hl3 i hi, hs47v, hs47, mkList_getD _ 0 12 _ i hi, mkList_getD _ 0 12 _ i hi, Nat.zero_add]
    dsimp only [ex1, exK, extractLeafWin]; exact mergeSplit3_extract_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k1_10, k1_11⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9, k2_10, k2_11⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9, k3_10, k3_11⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k4_10, k4_11⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9, k5_10, k5_11⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9, k6_10, k6_11⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9, k7_10, k7_11⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 2 0) (SA 3 2 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b8F0.2) (fHi 0 b8F0.2),
    mk (sgn 4 2 0) (SA 4 2 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b8F0.2) (fHi 1 b8F0.2),
    mk (sgn 5 2 0) (SA 5 2 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b8F0.2) (fHi 2 b8F0.2),
    mk (sgn 6 2 0) (SA 6 2 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b8F0.2) (fHi 3 b8F0.2),
    mk (sgn 7 2 0) (SA 7 2 0) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b8F1.2) (fHi 0 b8F1.2),
    mk (sgn 8 2 0) (SA 8 2 0) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b8F1.2) (fHi 1 b8F1.2),
    mk (sgn 3 3 0) (SA 3 3 0) _ k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (hlw 6 (by decide)) (fLo 2 b8F1.2) (fHi 2 b8F1.2),
    mk (sgn 4 3 0) (SA 4 3 0) _ k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (hlw 7 (by decide)) (fLo 3 b8F1.2) (fHi 3 b8F1.2),
    mk (sgn 5 3 0) (SA 5 3 0) _ k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (hlw 8 (by decide)) (fLo 0 b8F2.2) (fHi 0 b8F2.2),
    mk (sgn 6 3 0) (SA 6 3 0) _ k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (hlw 9 (by decide)) (fLo 1 b8F2.2) (fHi 1 b8F2.2),
    mk (sgn 7 3 0) (SA 7 3 0) _ k1_10 k2_10 k3_10 k4_10 k5_10 k6_10 k7_10 (hlw 10 (by decide)) (fLo 2 b8F2.2) (fHi 2 b8F2.2),
    mk (sgn 8 3 0) (SA 8 3 0) _ k1_11 k2_11 k3_11 k4_11 k5_11 k6_11 k7_11 (hlw 11 (by decide)) (fLo 3 b8F2.2) (fHi 3 b8F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) (blkL blk9.1 0) (blkH blk9.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB9 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB9, initB9Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P36 N36 _ (fl36 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB9 blk9.1 blk9.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl36 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (blkL blk10.1 0) (blkH blk10.1 0) ∧ tPair G M96 (sgn 2 0 1) (blkL blk10.1 1) (blkH blk10.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB10 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.1 := by
    intro M hM
    dsimp only [initB10, initB10Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P37 N37 _ (fl37 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P38 N38 _ (fl38 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1) (sgn 2 0 1) (SA 1 0 1) (SA 2 0 1) initB10 blk10.1 blk10.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl37 _, fl38 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 0 1) (g1 b11F0.1 0) (g2 b11F0.1 0) ∧ tPair G M96 (sgn 4 0 1) (g1 b11F0.1 1) (g2 b11F0.1 1) ∧ tPair G M96 (sgn 5 0 1) (g1 b11F0.1 2) (g2 b11F0.1 2) ∧ tPair G M96 (sgn 6 0 1) (g1 b11F0.1 3) (g2 b11F0.1 3) ∧ tPair G M96 (sgn 7 0 1) (g1 b11F1.1 0) (g2 b11F1.1 0) ∧ tPair G M96 (sgn 8 0 1) (g1 b11F1.1 1) (g2 b11F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB11 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2 := by
    intro M hM
    dsimp only [initB11, initB11Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 0 1) P39 N39 _ (fl39 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 0 1) P40 N40 _ (fl40 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 0 1) P41 N41 _ (fl41 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 0 1) P42 N42 _ (fl42 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 0 1) P43 N43 _ (fl43 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 0 1) P44 N44 _ (fl44 _)
    exact CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc9 (ZMod M)), z = cast9 (fun x : ℕ => (x : ZMod M)) initB11 ^ k → z.c0.re = sumK G k M (sgn 3 0 1) ∧ z.c0.im = sumK G k M (sgn 4 0 1) ∧ z.c1.re = sumK G k M (sgn 5 0 1) ∧ z.c1.im = sumK G k M (sgn 6 0 1) ∧ z.c2.re = sumK G k M (sgn 7 0 1) ∧ z.c2.im = sumK G k M (sgn 8 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl39 _, fl40 _, fl41 _, fl42 _, fl43 _, fl44 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc9 (ZMod M)) (fun N => q9Ops (natOpsZ N)) (fun M => cast9 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q9Good (natGoodZ hM)) 6 get_Cyc9 initB11 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 6, b11GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc9 v1 i) (get_Cyc9 v2 i) (get_Cyc9 v3 i) (get_Cyc9 v4 i) (get_Cyc9 v5 i) (get_Cyc9 v6 i) (get_Cyc9 v7 i) := fun i hi => by dsimp only [b11GetLW]; rw [b11LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 0 1) (SA 3 0 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b11F0.2) (fHi 0 b11F0.2),
    mk (sgn 4 0 1) (SA 4 0 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b11F0.2) (fHi 1 b11F0.2),
    mk (sgn 5 0 1) (SA 5 0 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b11F0.2) (fHi 2 b11F0.2),
    mk (sgn 6 0 1) (SA 6 0 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b11F0.2) (fHi 3 b11F0.2),
    mk (sgn 7 0 1) (SA 7 0 1) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b11F1.2) (fHi 0 b11F1.2),
    mk (sgn 8 0 1) (SA 8 0 1) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b11F1.2) (fHi 1 b11F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block12_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk12.1 0) (blkH blk12.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB12 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.1 := by
    intro M hM
    dsimp only [initB12, initB12Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P45 N45 _ (fl45 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB12 blk12.1 blk12.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl45 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block13_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (blkL blk13.1 0) (blkH blk13.1 0) ∧ tPair G M96 (sgn 2 1 1) (blkL blk13.1 1) (blkH blk13.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB13 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.2.1 := by
    intro M hM
    dsimp only [initB13, initB13Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P46 N46 _ (fl46 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P47 N47 _ (fl47 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1) (sgn 2 1 1) (SA 1 1 1) (SA 2 1 1) initB13 blk13.1 blk13.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl46 _, fl47 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block14_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 1 1) (g1 b14F0.1 0) (g2 b14F0.1 0) ∧ tPair G M96 (sgn 4 1 1) (g1 b14F0.1 1) (g2 b14F0.1 1) ∧ tPair G M96 (sgn 5 1 1) (g1 b14F0.1 2) (g2 b14F0.1 2) ∧ tPair G M96 (sgn 6 1 1) (g1 b14F0.1 3) (g2 b14F0.1 3) ∧ tPair G M96 (sgn 7 1 1) (g1 b14F1.1 0) (g2 b14F1.1 0) ∧ tPair G M96 (sgn 8 1 1) (g1 b14F1.1 1) (g2 b14F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB14 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.2.2 := by
    intro M hM
    dsimp only [initB14, initB14Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P48 N48 _ (fl48 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 1 1) P49 N49 _ (fl49 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 1 1) P50 N50 _ (fl50 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 1 1) P51 N51 _ (fl51 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 1 1) P52 N52 _ (fl52 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 1 1) P53 N53 _ (fl53 _)
    exact CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc9 (ZMod M)), z = cast9 (fun x : ℕ => (x : ZMod M)) initB14 ^ k → z.c0.re = sumK G k M (sgn 3 1 1) ∧ z.c0.im = sumK G k M (sgn 4 1 1) ∧ z.c1.re = sumK G k M (sgn 5 1 1) ∧ z.c1.im = sumK G k M (sgn 6 1 1) ∧ z.c2.re = sumK G k M (sgn 7 1 1) ∧ z.c2.im = sumK G k M (sgn 8 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl48 _, fl49 _, fl50 _, fl51 _, fl52 _, fl53 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc9 (ZMod M)) (fun N => q9Ops (natOpsZ N)) (fun M => cast9 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q9Good (natGoodZ hM)) 6 get_Cyc9 initB14 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 6, b14GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc9 v1 i) (get_Cyc9 v2 i) (get_Cyc9 v3 i) (get_Cyc9 v4 i) (get_Cyc9 v5 i) (get_Cyc9 v6 i) (get_Cyc9 v7 i) := fun i hi => by dsimp only [b14GetLW]; rw [b14LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 1 1) (SA 3 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b14F0.2) (fHi 0 b14F0.2),
    mk (sgn 4 1 1) (SA 4 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b14F0.2) (fHi 1 b14F0.2),
    mk (sgn 5 1 1) (SA 5 1 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b14F0.2) (fHi 2 b14F0.2),
    mk (sgn 6 1 1) (SA 6 1 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b14F0.2) (fHi 3 b14F0.2),
    mk (sgn 7 1 1) (SA 7 1 1) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b14F1.2) (fHi 0 b14F1.2),
    mk (sgn 8 1 1) (SA 8 1 1) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b14F1.2) (fHi 1 b14F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block15_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 2 1) (blkL blk15.1 0) (blkH blk15.1 0) ∧ tPair G M96 (sgn 0 3 1) (blkL blk15.1 1) (blkH blk15.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB15 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.2.2).re.1, (((tfQ (ZMod M)).fwd (R1 M)).2.2.2).im.1⟩ : Qi (ZMod M)) := by
    intro M hM
    dsimp only [initB15, initB15Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 2 1) P54 N54 _ (fl54 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 0 3 1) P55 N55 _ (fl55 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 0 2 1) (sgn 0 3 1) (SA 0 2 1) (SA 0 3 1) initB15 blk15.1 blk15.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← O08DStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl54 _, fl55 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block16_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 2 1) (g1 b16F0.1 0) (g2 b16F0.1 0) ∧ tPair G M96 (sgn 2 2 1) (g1 b16F0.1 1) (g2 b16F0.1 1) ∧ tPair G M96 (sgn 1 3 1) (g1 b16F0.1 2) (g2 b16F0.1 2) ∧ tPair G M96 (sgn 2 3 1) (g1 b16F0.1 3) (g2 b16F0.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (castW (fun x : ℕ => (x : ZMod M))) initB16 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.2.2).re.2.1, (((tfQ (ZMod M)).fwd (R1 M)).2.2.2).im.2.1⟩ : Qi (Qw (ZMod M))) := by
    intro M hM
    dsimp only [initB16, initB16Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 2 1) P56 N56 _ (fl56 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 2 1) P57 N57 _ (fl57 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 1 3 1) P58 N58 _ (fl58 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 2 3 1) P59 N59 _ (fl59 _)
    exact QuadraticAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Qw (ZMod M))), z = castI (castW (fun x : ℕ => (x : ZMod M))) initB16 ^ k → z.re.re = sumK G k M (sgn 1 2 1) ∧ z.re.im = sumK G k M (sgn 2 2 1) ∧ z.im.re = sumK G k M (sgn 1 3 1) ∧ z.im.im = sumK G k M (sgn 2 3 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← qi_snd_fst_pow _ k, ← htf]; dsimp only
    exact ⟨fl56 _, fl57 _, fl58 _, fl59 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (Qw (ZMod M))) (fun N => qiOps (qwOps (natOpsZ N))) (fun M => castI (castW (fun z : ℕ => (z : ZMod M)))) (fun N M hM => qiGood (qwGood (natGoodZ hM))) 4 get_Qi_Qw initB16 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b16GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Qw v1 i) (get_Qi_Qw v2 i) (get_Qi_Qw v3 i) (get_Qi_Qw v4 i) (get_Qi_Qw v5 i) (get_Qi_Qw v6 i) (get_Qi_Qw v7 i) := fun i hi => by dsimp only [b16GetLW]; rw [b16LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 2 1) (SA 1 2 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b16F0.2) (fHi 0 b16F0.2),
    mk (sgn 2 2 1) (SA 2 2 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b16F0.2) (fHi 1 b16F0.2),
    mk (sgn 1 3 1) (SA 1 3 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b16F0.2) (fHi 2 b16F0.2),
    mk (sgn 2 3 1) (SA 2 3 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b16F0.2) (fHi 3 b16F0.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block17_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 2 1) (g1 b17F0.1 0) (g2 b17F0.1 0) ∧ tPair G M96 (sgn 4 2 1) (g1 b17F0.1 1) (g2 b17F0.1 1) ∧ tPair G M96 (sgn 5 2 1) (g1 b17F0.1 2) (g2 b17F0.1 2) ∧ tPair G M96 (sgn 6 2 1) (g1 b17F0.1 3) (g2 b17F0.1 3) ∧ tPair G M96 (sgn 7 2 1) (g1 b17F1.1 0) (g2 b17F1.1 0) ∧ tPair G M96 (sgn 8 2 1) (g1 b17F1.1 1) (g2 b17F1.1 1) ∧ tPair G M96 (sgn 3 3 1) (g1 b17F1.1 2) (g2 b17F1.1 2) ∧ tPair G M96 (sgn 4 3 1) (g1 b17F1.1 3) (g2 b17F1.1 3) ∧ tPair G M96 (sgn 5 3 1) (g1 b17F2.1 0) (g2 b17F2.1 0) ∧ tPair G M96 (sgn 6 3 1) (g1 b17F2.1 1) (g2 b17F2.1 1) ∧ tPair G M96 (sgn 7 3 1) (g1 b17F2.1 2) (g2 b17F2.1 2) ∧ tPair G M96 (sgn 8 3 1) (g1 b17F2.1 3) (g2 b17F2.1 3) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (cast9 (fun x : ℕ => (x : ZMod M))) initB17 = (⟨(((tfQ (ZMod M)).fwd (R1 M)).2.2.2).re.2.2, (((tfQ (ZMod M)).fwd (R1 M)).2.2.2).im.2.2⟩ : Qi (Cyc9 (ZMod M))) := by
    intro M hM
    dsimp only [initB17, initB17Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 2 1) P60 N60 _ (fl60 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 2 1) P61 N61 _ (fl61 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 2 1) P62 N62 _ (fl62 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 2 1) P63 N63 _ (fl63 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 2 1) P64 N64 _ (fl64 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 2 1) P65 N65 _ (fl65 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 3 3 1) P66 N66 _ (fl66 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 4 3 1) P67 N67 _ (fl67 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 5 3 1) P68 N68 _ (fl68 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 6 3 1) P69 N69 _ (fl69 _)
    have c10 := sb_sumL_eq hM (hre_M M) (sgn 7 3 1) P70 N70 _ (fl70 _)
    have c11 := sb_sumL_eq hM (hre_M M) (sgn 8 3 1) P71 N71 _ (fl71 _)
    exact QuadraticAlgebra.ext (CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)) (CubicAlgebra.ext (QuadraticAlgebra.ext c6 c7) (QuadraticAlgebra.ext c8 c9) (QuadraticAlgebra.ext c10 c11))
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (Cyc9 (ZMod M))), z = castI (cast9 (fun x : ℕ => (x : ZMod M))) initB17 ^ k → z.re.c0.re = sumK G k M (sgn 3 2 1) ∧ z.re.c0.im = sumK G k M (sgn 4 2 1) ∧ z.re.c1.re = sumK G k M (sgn 5 2 1) ∧ z.re.c1.im = sumK G k M (sgn 6 2 1) ∧ z.re.c2.re = sumK G k M (sgn 7 2 1) ∧ z.re.c2.im = sumK G k M (sgn 8 2 1) ∧ z.im.c0.re = sumK G k M (sgn 3 3 1) ∧ z.im.c0.im = sumK G k M (sgn 4 3 1) ∧ z.im.c1.re = sumK G k M (sgn 5 3 1) ∧ z.im.c1.im = sumK G k M (sgn 6 3 1) ∧ z.im.c2.re = sumK G k M (sgn 7 3 1) ∧ z.im.c2.im = sumK G k M (sgn 8 3 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => w.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← qi_snd_snd_pow _ k, ← htf]; dsimp only
    exact ⟨fl60 _, fl61 _, fl62 _, fl63 _, fl64 _, fl65 _, fl66 _, fl67 _, fl68 _, fl69 _, fl70 _, fl71 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨s1, hs1v, hs1⟩ := val_eq b17S1; unfold runS1 at hs1; simp only [bindZ_eq] at hs1
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB17 hM1 _
  rw [he1, shl23_eq] at hs1
  obtain ⟨s2, hs2v, hs2⟩ := val_eq b17S2; unfold runS2 at hs2; simp only [bindZ_eq] at hs2
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits dec7_lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB17 hM2 _
  rw [he2, shl23_eq] at hs2
  have ht2eq : b17S2.1.1 = t2_3 := (congrArg Prod.fst hs2v).trans (congrArg Prod.fst hs2)
  have hl2 : ∀ i < 12, b17S2.1.2.getD i zeroL1 = exK mW_ext mR_ext (bV 2) 2 (get_Qi_Cyc9 v2 i) := fun i hi => by rw [congrArg Prod.snd hs2v, congrArg Prod.snd hs2, mkList_getD _ 0 12 _ i hi, Nat.zero_add]
  obtain ⟨s3, hs3v, hs3⟩ := val_eq b17S3; unfold runS3 at hs3; simp only [bindZ_eq] at hs3; rw [ht2eq] at hs3
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits dec7_lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB17 t2_3 ht2 hM3 _
  rw [he3, shl23_eq] at hs3
  have ht3eq : b17S3.1.1 = t3_5 := (congrArg Prod.fst hs3v).trans (congrArg Prod.fst hs3)
  have hl3 : ∀ i < 12, b17S3.1.2.getD i zeroL1 = exK mW_ext mR_ext (bV 3) 3 (get_Qi_Cyc9 v3 i) := fun i hi => by rw [congrArg Prod.snd hs3v, congrArg Prod.snd hs3, mkList_getD _ 0 12 _ i hi, Nat.zero_add]
  obtain ⟨s47, hs47v, hs47⟩ := val_eq b17S47; unfold runS47 at hs47; simp only [bindZ_eq] at hs47; rw [ht3eq, ht2eq] at hs47
  obtain ⟨v4, v5, v6, v7, hc4, hc5, hc6, hc7, he47⟩ := chain7B3_ex_poly (Y := fun M => Qi (Cyc9 (ZMod M))) (fun N => qiOps (q9Ops (natOpsZ N))) (fun M => castI (cast9 (fun z : ℕ => (z : ZMod M)))) lenBits dec7_lenBits (fun N M hM => qiGood (q9Good (natGoodZ hM))) initB17 t2_3 t3_5 ht2 ht3 hM4 hM5 hM6 hM7
  rw [he47, ones_shiftRight (by decide : len 5 ≤ len 4), ones_shiftRight (by decide : len 6 ≤ len 4), ones_shiftRight (by decide : len 7 ≤ len 4), shl23_eq] at hs47
  have hlw : ∀ i < 12, b17GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi_Cyc9 v1 i) (get_Qi_Cyc9 v2 i) (get_Qi_Cyc9 v3 i) (get_Qi_Cyc9 v4 i) (get_Qi_Cyc9 v5 i) (get_Qi_Cyc9 v6 i) (get_Qi_Cyc9 v7 i) := fun i hi => by
    dsimp only [b17GetLW]; rw [hs1v, hs1, hl2 i hi, hl3 i hi, hs47v, hs47, mkList_getD _ 0 12 _ i hi, mkList_getD _ 0 12 _ i hi, Nat.zero_add]
    dsimp only [ex1, exK, extractLeafWin]; exact mergeSplit3_extract_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k1_10, k1_11⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9, k2_10, k2_11⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9, k3_10, k3_11⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k4_10, k4_11⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9, k5_10, k5_11⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9, k6_10, k6_11⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9, k7_10, k7_11⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 2 1) (SA 3 2 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b17F0.2) (fHi 0 b17F0.2),
    mk (sgn 4 2 1) (SA 4 2 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b17F0.2) (fHi 1 b17F0.2),
    mk (sgn 5 2 1) (SA 5 2 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b17F0.2) (fHi 2 b17F0.2),
    mk (sgn 6 2 1) (SA 6 2 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b17F0.2) (fHi 3 b17F0.2),
    mk (sgn 7 2 1) (SA 7 2 1) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b17F1.2) (fHi 0 b17F1.2),
    mk (sgn 8 2 1) (SA 8 2 1) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b17F1.2) (fHi 1 b17F1.2),
    mk (sgn 3 3 1) (SA 3 3 1) _ k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (hlw 6 (by decide)) (fLo 2 b17F1.2) (fHi 2 b17F1.2),
    mk (sgn 4 3 1) (SA 4 3 1) _ k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (hlw 7 (by decide)) (fLo 3 b17F1.2) (fHi 3 b17F1.2),
    mk (sgn 5 3 1) (SA 5 3 1) _ k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (hlw 8 (by decide)) (fLo 0 b17F2.2) (fHi 0 b17F2.2),
    mk (sgn 6 3 1) (SA 6 3 1) _ k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (hlw 9 (by decide)) (fLo 1 b17F2.2) (fHi 1 b17F2.2),
    mk (sgn 7 3 1) (SA 7 3 1) _ k1_10 k2_10 k3_10 k4_10 k5_10 k6_10 k7_10 (hlw 10 (by decide)) (fLo 2 b17F2.2) (fHi 2 b17F2.2),
    mk (sgn 8 3 1) (SA 8 3 1) _ k1_11 k2_11 k3_11 k4_11 k5_11 k6_11 k7_11 (hlw 11 (by decide)) (fLo 3 b17F2.2) (fHi 3 b17F2.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 95) (hc : a.Coprime 95) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q95 lastLoV_q95))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q95 lastHiV_q95))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 95 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 95 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |O08DIntegerNode.psi 95 a x - (x : ℝ) / ((95 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 7 72 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (95 : ℕ).totient = 72 := by decide
  have habs : ∀ k < nodes, |((95 : ℕ).totient : ℤ) * shortLoGen 95 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((95 : ℕ).totient : ℤ) * shortHiGen 95 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 95 72 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((95 : ℕ).totient : ℤ) * shortLoGen 95 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 72 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((95 : ℕ).totient : ℤ) * shortHiGen 95 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 72 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((95 : ℕ).totient : ℤ) * shortLoGen 95 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((95 : ℕ).totient : ℤ) * shortHiGen 95 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, O08DScale17Boxes.Contains
      (boxWith 1 2 95 31 7 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 95 B0 logBin a (4 * (start + k))) (shortHiGen 95 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 95 : ℝ) * O08DIntegerNode.psi 95 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 95) (E := 31) (E0 := 7) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 95 B0 a _).1, (shortBox16_eq 95 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q95
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 95) (E := 31) (E0 := 7) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q95 {a x : ℕ} (ha : a < 95) (hc : a.Coprime 95) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi 95 a x - (x : ℝ) / ((95 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |O08DIntegerNode.psi 95 a x - (x : ℝ) / ((95 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2⟩ := block1_sound hM96
  obtain ⟨hb3, hb4, hb5, hb6, hb7, hb8⟩ := block2_sound hM96
  have hb9 := block3_sound hM96
  obtain ⟨hb10, hb11⟩ := block4_sound hM96
  obtain ⟨hb12, hb13, hb14, hb15, hb16, hb17⟩ := block5_sound hM96
  obtain ⟨hb18, hb19⟩ := block6_sound hM96
  obtain ⟨hb20, hb21, hb22, hb23⟩ := block7_sound hM96
  obtain ⟨hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32, hb33, hb34, hb35⟩ := block8_sound hM96
  have hb36 := block9_sound hM96
  obtain ⟨hb37, hb38⟩ := block10_sound hM96
  obtain ⟨hb39, hb40, hb41, hb42, hb43, hb44⟩ := block11_sound hM96
  have hb45 := block12_sound hM96
  obtain ⟨hb46, hb47⟩ := block13_sound hM96
  obtain ⟨hb48, hb49, hb50, hb51, hb52, hb53⟩ := block14_sound hM96
  obtain ⟨hb54, hb55⟩ := block15_sound hM96
  obtain ⟨hb56, hb57, hb58, hb59⟩ := block16_sound hM96
  obtain ⟨hb60, hb61, hb62, hb63, hb64, hb65, hb66, hb67, hb68, hb69, hb70, hb71⟩ := block17_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 l44 l45 l46 l47 l48 l49 l50 l51 l52 l53 l54 l55 l56 l57 l58 l59 l60 l61 l62 l63 l64 l65 l66 l67 l68 l69 l70 l71 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 4 0 0) l4 h4 → tPair G M96 (sgn 5 0 0) l5 h5 → tPair G M96 (sgn 6 0 0) l6 h6 → tPair G M96 (sgn 7 0 0) l7 h7 → tPair G M96 (sgn 8 0 0) l8 h8 → tPair G M96 (sgn 0 1 0) l9 h9 → tPair G M96 (sgn 1 1 0) l10 h10 → tPair G M96 (sgn 2 1 0) l11 h11 → tPair G M96 (sgn 3 1 0) l12 h12 → tPair G M96 (sgn 4 1 0) l13 h13 → tPair G M96 (sgn 5 1 0) l14 h14 → tPair G M96 (sgn 6 1 0) l15 h15 → tPair G M96 (sgn 7 1 0) l16 h16 → tPair G M96 (sgn 8 1 0) l17 h17 → tPair G M96 (sgn 0 2 0) l18 h18 → tPair G M96 (sgn 0 3 0) l19 h19 → tPair G M96 (sgn 1 2 0) l20 h20 → tPair G M96 (sgn 2 2 0) l21 h21 → tPair G M96 (sgn 1 3 0) l22 h22 → tPair G M96 (sgn 2 3 0) l23 h23 → tPair G M96 (sgn 3 2 0) l24 h24 → tPair G M96 (sgn 4 2 0) l25 h25 → tPair G M96 (sgn 5 2 0) l26 h26 → tPair G M96 (sgn 6 2 0) l27 h27 → tPair G M96 (sgn 7 2 0) l28 h28 → tPair G M96 (sgn 8 2 0) l29 h29 → tPair G M96 (sgn 3 3 0) l30 h30 → tPair G M96 (sgn 4 3 0) l31 h31 → tPair G M96 (sgn 5 3 0) l32 h32 → tPair G M96 (sgn 6 3 0) l33 h33 → tPair G M96 (sgn 7 3 0) l34 h34 → tPair G M96 (sgn 8 3 0) l35 h35 → tPair G M96 (sgn 0 0 1) l36 h36 → tPair G M96 (sgn 1 0 1) l37 h37 → tPair G M96 (sgn 2 0 1) l38 h38 → tPair G M96 (sgn 3 0 1) l39 h39 → tPair G M96 (sgn 4 0 1) l40 h40 → tPair G M96 (sgn 5 0 1) l41 h41 → tPair G M96 (sgn 6 0 1) l42 h42 → tPair G M96 (sgn 7 0 1) l43 h43 → tPair G M96 (sgn 8 0 1) l44 h44 → tPair G M96 (sgn 0 1 1) l45 h45 → tPair G M96 (sgn 1 1 1) l46 h46 → tPair G M96 (sgn 2 1 1) l47 h47 → tPair G M96 (sgn 3 1 1) l48 h48 → tPair G M96 (sgn 4 1 1) l49 h49 → tPair G M96 (sgn 5 1 1) l50 h50 → tPair G M96 (sgn 6 1 1) l51 h51 → tPair G M96 (sgn 7 1 1) l52 h52 → tPair G M96 (sgn 8 1 1) l53 h53 → tPair G M96 (sgn 0 2 1) l54 h54 → tPair G M96 (sgn 0 3 1) l55 h55 → tPair G M96 (sgn 1 2 1) l56 h56 → tPair G M96 (sgn 2 2 1) l57 h57 → tPair G M96 (sgn 1 3 1) l58 h58 → tPair G M96 (sgn 2 3 1) l59 h59 → tPair G M96 (sgn 3 2 1) l60 h60 → tPair G M96 (sgn 4 2 1) l61 h61 → tPair G M96 (sgn 5 2 1) l62 h62 → tPair G M96 (sgn 6 2 1) l63 h63 → tPair G M96 (sgn 7 2 1) l64 h64 → tPair G M96 (sgn 8 2 1) l65 h65 → tPair G M96 (sgn 3 3 1) l66 h66 → tPair G M96 (sgn 4 3 1) l67 h67 → tPair G M96 (sgn 5 3 1) l68 h68 → tPair G M96 (sgn 6 3 1) l69 h69 → tPair G M96 (sgn 7 3 1) l70 h70 → tPair G M96 (sgn 8 3 1) l71 h71 →
      checkAll (buildLinTabS loLineW_q95 lastLoV_q95) (buildLinTabS hiLineW_q95 lastHiV_q95) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47, l48, l49, l50, l51, l52, l53, l54, l55, l56, l57, l58, l59, l60, l61, l62, l63, l64, l65, l66, l67, l68, l69, l70, l71⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71⟩ = true →
      |O08DIntegerNode.psi 95 a x - (x : ℝ) / ((95 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 l44 l45 l46 l47 l48 l49 l50 l51 l52 l53 l54 l55 l56 l57 l58 l59 l60 l61 l62 l63 l64 l65 l66 l67 l68 l69 l70 l71 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 a70 a71 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 95 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 95 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47, l48, l49, l50, l51, l52, l53, l54, l55, l56, l57, l58, l59, l60, l61, l62, l63, l64, l65, l66, l67, l68, l69, l70, l71⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71⟩ hM96 ha hc hx10 hx11 linSpec_q95.1 linSpec_q95.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a3.1.trans (fl3 uL).symm)) ((a4.1.trans (fl4 uL).symm))) (QuadraticAlgebra.ext ((a5.1.trans (fl5 uL).symm)) ((a6.1.trans (fl6 uL).symm))) (QuadraticAlgebra.ext ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)))))) (Prod.ext (Prod.ext ((a9.1.trans (fl9 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a12.1.trans (fl12 uL).symm)) ((a13.1.trans (fl13 uL).symm))) (QuadraticAlgebra.ext ((a14.1.trans (fl14 uL).symm)) ((a15.1.trans (fl15 uL).symm))) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm)))))) (QuadraticAlgebra.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a20.1.trans (fl20 uL).symm)) ((a21.1.trans (fl21 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a24.1.trans (fl24 uL).symm)) ((a25.1.trans (fl25 uL).symm))) (QuadraticAlgebra.ext ((a26.1.trans (fl26 uL).symm)) ((a27.1.trans (fl27 uL).symm))) (QuadraticAlgebra.ext ((a28.1.trans (fl28 uL).symm)) ((a29.1.trans (fl29 uL).symm)))))) (Prod.ext ((a19.1.trans (fl19 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a22.1.trans (fl22 uL).symm)) ((a23.1.trans (fl23 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a30.1.trans (fl30 uL).symm)) ((a31.1.trans (fl31 uL).symm))) (QuadraticAlgebra.ext ((a32.1.trans (fl32 uL).symm)) ((a33.1.trans (fl33 uL).symm))) (QuadraticAlgebra.ext ((a34.1.trans (fl34 uL).symm)) ((a35.1.trans (fl35 uL).symm))))))))) (Prod.ext (Prod.ext ((a36.1.trans (fl36 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a37.1.trans (fl37 uL).symm)) ((a38.1.trans (fl38 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a39.1.trans (fl39 uL).symm)) ((a40.1.trans (fl40 uL).symm))) (QuadraticAlgebra.ext ((a41.1.trans (fl41 uL).symm)) ((a42.1.trans (fl42 uL).symm))) (QuadraticAlgebra.ext ((a43.1.trans (fl43 uL).symm)) ((a44.1.trans (fl44 uL).symm)))))) (Prod.ext (Prod.ext ((a45.1.trans (fl45 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a46.1.trans (fl46 uL).symm)) ((a47.1.trans (fl47 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a48.1.trans (fl48 uL).symm)) ((a49.1.trans (fl49 uL).symm))) (QuadraticAlgebra.ext ((a50.1.trans (fl50 uL).symm)) ((a51.1.trans (fl51 uL).symm))) (QuadraticAlgebra.ext ((a52.1.trans (fl52 uL).symm)) ((a53.1.trans (fl53 uL).symm)))))) (QuadraticAlgebra.ext (Prod.ext ((a54.1.trans (fl54 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a56.1.trans (fl56 uL).symm)) ((a57.1.trans (fl57 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a60.1.trans (fl60 uL).symm)) ((a61.1.trans (fl61 uL).symm))) (QuadraticAlgebra.ext ((a62.1.trans (fl62 uL).symm)) ((a63.1.trans (fl63 uL).symm))) (QuadraticAlgebra.ext ((a64.1.trans (fl64 uL).symm)) ((a65.1.trans (fl65 uL).symm)))))) (Prod.ext ((a55.1.trans (fl55 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a58.1.trans (fl58 uL).symm)) ((a59.1.trans (fl59 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a66.1.trans (fl66 uL).symm)) ((a67.1.trans (fl67 uL).symm))) (QuadraticAlgebra.ext ((a68.1.trans (fl68 uL).symm)) ((a69.1.trans (fl69 uL).symm))) (QuadraticAlgebra.ext ((a70.1.trans (fl70 uL).symm)) ((a71.1.trans (fl71 uL).symm)))))))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a3.2.trans (fl3 uH).symm)) ((a4.2.trans (fl4 uH).symm))) (QuadraticAlgebra.ext ((a5.2.trans (fl5 uH).symm)) ((a6.2.trans (fl6 uH).symm))) (QuadraticAlgebra.ext ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)))))) (Prod.ext (Prod.ext ((a9.2.trans (fl9 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a12.2.trans (fl12 uH).symm)) ((a13.2.trans (fl13 uH).symm))) (QuadraticAlgebra.ext ((a14.2.trans (fl14 uH).symm)) ((a15.2.trans (fl15 uH).symm))) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm)))))) (QuadraticAlgebra.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a20.2.trans (fl20 uH).symm)) ((a21.2.trans (fl21 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a24.2.trans (fl24 uH).symm)) ((a25.2.trans (fl25 uH).symm))) (QuadraticAlgebra.ext ((a26.2.trans (fl26 uH).symm)) ((a27.2.trans (fl27 uH).symm))) (QuadraticAlgebra.ext ((a28.2.trans (fl28 uH).symm)) ((a29.2.trans (fl29 uH).symm)))))) (Prod.ext ((a19.2.trans (fl19 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a22.2.trans (fl22 uH).symm)) ((a23.2.trans (fl23 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a30.2.trans (fl30 uH).symm)) ((a31.2.trans (fl31 uH).symm))) (QuadraticAlgebra.ext ((a32.2.trans (fl32 uH).symm)) ((a33.2.trans (fl33 uH).symm))) (QuadraticAlgebra.ext ((a34.2.trans (fl34 uH).symm)) ((a35.2.trans (fl35 uH).symm))))))))) (Prod.ext (Prod.ext ((a36.2.trans (fl36 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a37.2.trans (fl37 uH).symm)) ((a38.2.trans (fl38 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a39.2.trans (fl39 uH).symm)) ((a40.2.trans (fl40 uH).symm))) (QuadraticAlgebra.ext ((a41.2.trans (fl41 uH).symm)) ((a42.2.trans (fl42 uH).symm))) (QuadraticAlgebra.ext ((a43.2.trans (fl43 uH).symm)) ((a44.2.trans (fl44 uH).symm)))))) (Prod.ext (Prod.ext ((a45.2.trans (fl45 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a46.2.trans (fl46 uH).symm)) ((a47.2.trans (fl47 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a48.2.trans (fl48 uH).symm)) ((a49.2.trans (fl49 uH).symm))) (QuadraticAlgebra.ext ((a50.2.trans (fl50 uH).symm)) ((a51.2.trans (fl51 uH).symm))) (QuadraticAlgebra.ext ((a52.2.trans (fl52 uH).symm)) ((a53.2.trans (fl53 uH).symm)))))) (QuadraticAlgebra.ext (Prod.ext ((a54.2.trans (fl54 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a56.2.trans (fl56 uH).symm)) ((a57.2.trans (fl57 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a60.2.trans (fl60 uH).symm)) ((a61.2.trans (fl61 uH).symm))) (QuadraticAlgebra.ext ((a62.2.trans (fl62 uH).symm)) ((a63.2.trans (fl63 uH).symm))) (QuadraticAlgebra.ext ((a64.2.trans (fl64 uH).symm)) ((a65.2.trans (fl65 uH).symm)))))) (Prod.ext ((a55.2.trans (fl55 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a58.2.trans (fl58 uH).symm)) ((a59.2.trans (fl59 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a66.2.trans (fl66 uH).symm)) ((a67.2.trans (fl67 uH).symm))) (QuadraticAlgebra.ext ((a68.2.trans (fl68 uH).symm)) ((a69.2.trans (fl69 uH).symm))) (QuadraticAlgebra.ext ((a70.2.trans (fl70 uH).symm)) ((a71.2.trans (fl71 uH).symm)))))))))) hchk
  exact hwrap (blkL blk0.1 0) (blkL blk1.1 0) (blkL blk1.1 1) (g1 b2F0.1 0) (g1 b2F0.1 1) (g1 b2F0.1 2) (g1 b2F0.1 3) (g1 b2F1.1 0) (g1 b2F1.1 1) (blkL blk3.1 0) (blkL blk4.1 0) (blkL blk4.1 1) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (g1 b5F1.1 0) (g1 b5F1.1 1) (blkL blk6.1 0) (blkL blk6.1 1) (g1 b7F0.1 0) (g1 b7F0.1 1) (g1 b7F0.1 2) (g1 b7F0.1 3) (g1 b8F0.1 0) (g1 b8F0.1 1) (g1 b8F0.1 2) (g1 b8F0.1 3) (g1 b8F1.1 0) (g1 b8F1.1 1) (g1 b8F1.1 2) (g1 b8F1.1 3) (g1 b8F2.1 0) (g1 b8F2.1 1) (g1 b8F2.1 2) (g1 b8F2.1 3) (blkL blk9.1 0) (blkL blk10.1 0) (blkL blk10.1 1) (g1 b11F0.1 0) (g1 b11F0.1 1) (g1 b11F0.1 2) (g1 b11F0.1 3) (g1 b11F1.1 0) (g1 b11F1.1 1) (blkL blk12.1 0) (blkL blk13.1 0) (blkL blk13.1 1) (g1 b14F0.1 0) (g1 b14F0.1 1) (g1 b14F0.1 2) (g1 b14F0.1 3) (g1 b14F1.1 0) (g1 b14F1.1 1) (blkL blk15.1 0) (blkL blk15.1 1) (g1 b16F0.1 0) (g1 b16F0.1 1) (g1 b16F0.1 2) (g1 b16F0.1 3) (g1 b17F0.1 0) (g1 b17F0.1 1) (g1 b17F0.1 2) (g1 b17F0.1 3) (g1 b17F1.1 0) (g1 b17F1.1 1) (g1 b17F1.1 2) (g1 b17F1.1 3) (g1 b17F2.1 0) (g1 b17F2.1 1) (g1 b17F2.1 2) (g1 b17F2.1 3) (blkH blk0.1 0) (blkH blk1.1 0) (blkH blk1.1 1) (g2 b2F0.1 0) (g2 b2F0.1 1) (g2 b2F0.1 2) (g2 b2F0.1 3) (g2 b2F1.1 0) (g2 b2F1.1 1) (blkH blk3.1 0) (blkH blk4.1 0) (blkH blk4.1 1) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (g2 b5F1.1 0) (g2 b5F1.1 1) (blkH blk6.1 0) (blkH blk6.1 1) (g2 b7F0.1 0) (g2 b7F0.1 1) (g2 b7F0.1 2) (g2 b7F0.1 3) (g2 b8F0.1 0) (g2 b8F0.1 1) (g2 b8F0.1 2) (g2 b8F0.1 3) (g2 b8F1.1 0) (g2 b8F1.1 1) (g2 b8F1.1 2) (g2 b8F1.1 3) (g2 b8F2.1 0) (g2 b8F2.1 1) (g2 b8F2.1 2) (g2 b8F2.1 3) (blkH blk9.1 0) (blkH blk10.1 0) (blkH blk10.1 1) (g2 b11F0.1 0) (g2 b11F0.1 1) (g2 b11F0.1 2) (g2 b11F0.1 3) (g2 b11F1.1 0) (g2 b11F1.1 1) (blkH blk12.1 0) (blkH blk13.1 0) (blkH blk13.1 1) (g2 b14F0.1 0) (g2 b14F0.1 1) (g2 b14F0.1 2) (g2 b14F0.1 3) (g2 b14F1.1 0) (g2 b14F1.1 1) (blkH blk15.1 0) (blkH blk15.1 1) (g2 b16F0.1 0) (g2 b16F0.1 1) (g2 b16F0.1 2) (g2 b16F0.1 3) (g2 b17F0.1 0) (g2 b17F0.1 1) (g2 b17F0.1 2) (g2 b17F0.1 3) (g2 b17F1.1 0) (g2 b17F1.1 1) (g2 b17F1.1 2) (g2 b17F1.1 3) (g2 b17F2.1 0) (g2 b17F2.1 1) (g2 b17F2.1 2) (g2 b17F2.1 3) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hb36 hb37 hb38 hb39 hb40 hb41 hb42 hb43 hb44 hb45 hb46 hb47 hb48 hb49 hb50 hb51 hb52 hb53 hb54 hb55 hb56 hb57 hb58 hb59 hb60 hb61 hb62 hb63 hb64 hb65 hb66 hb67 hb68 hb69 hb70 hb71 hv


end Q95
end
end O08DMod95
