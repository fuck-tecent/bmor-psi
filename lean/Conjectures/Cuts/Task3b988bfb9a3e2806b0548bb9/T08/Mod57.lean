import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Rows57
namespace O08DMod57
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q57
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
def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P18) (sumL r N18)
noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P19) (sumL r N19), sb (24 * len 2) (sumL r P20) (sumL r N20))
noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk7 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB8Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P21) (sumL r N21), sb (24 * len 2) (sumL r P22) (sumL r N22)), (sb (24 * len 2) (sumL r P23) (sumL r N23), sb (24 * len 2) (sumL r P24) (sumL r N24)), (sb (24 * len 2) (sumL r P25) (sumL r N25), sb (24 * len 2) (sumL r P26) (sumL r N26)))
noncomputable def initB8 : X6C ℕ := initB8Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB8 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB8 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def b8GetLW (i : ℕ) : LeafWin := b8LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8F0 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8F1 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
def initB9Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P27) (sumL r N27)
noncomputable def initB9 : ℕ := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB10Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29))
noncomputable def initB10 : (ℕ × ℕ) := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
def initB11Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31)), (sb (24 * len 2) (sumL r P32) (sumL r N32), sb (24 * len 2) (sumL r P33) (sumL r N33)), (sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35)))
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


end Q57
end
end O08DMod57

namespace O08DMod57
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16
noncomputable section
namespace Q57
private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q57 lastLoV_q57) fun loTab =>
  bindZ (buildLinTabS hiLineW_q57 lastHiV_q57) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (blkL blk1.1 0), (blkL blk1.1 1), (g1 b2F0.1 0), (g1 b2F0.1 1), (g1 b2F0.1 2), (g1 b2F0.1 3), (g1 b2F1.1 0), (g1 b2F1.1 1), (blkL blk3.1 0), (blkL blk4.1 0), (blkL blk4.1 1), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (g1 b5F1.1 0), (g1 b5F1.1 1), (blkL blk6.1 0), (blkL blk7.1 0), (blkL blk7.1 1), (g1 b8F0.1 0), (g1 b8F0.1 1), (g1 b8F0.1 2), (g1 b8F0.1 3), (g1 b8F1.1 0), (g1 b8F1.1 1), (blkL blk9.1 0), (blkL blk10.1 0), (blkL blk10.1 1), (g1 b11F0.1 0), (g1 b11F0.1 1), (g1 b11F0.1 2), (g1 b11F0.1 3), (g1 b11F1.1 0), (g1 b11F1.1 1)⟩ ⟨(blkH blk0.1 0), (blkH blk1.1 0), (blkH blk1.1 1), (g2 b2F0.1 0), (g2 b2F0.1 1), (g2 b2F0.1 2), (g2 b2F0.1 3), (g2 b2F1.1 0), (g2 b2F1.1 1), (blkH blk3.1 0), (blkH blk4.1 0), (blkH blk4.1 1), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (g2 b5F1.1 0), (g2 b5F1.1 1), (blkH blk6.1 0), (blkH blk7.1 0), (blkH blk7.1 1), (g2 b8F0.1 0), (g2 b8F0.1 1), (g2 b8F0.1 2), (g2 b8F0.1 3), (g2 b8F1.1 0), (g2 b8F1.1 1), (blkH blk9.1 0), (blkH blk10.1 0), (blkH blk10.1 1), (g2 b11F0.1 0), (g2 b11F0.1 1), (g2 b11F0.1 2), (g2 b11F0.1 3), (g2 b11F1.1 0), (g2 b11F1.1 1)⟩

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
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB3 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P9 N9 _ (fl9 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB3 blk3.1 blk3.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl9 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (blkL blk4.1 0) (blkH blk4.1 0) ∧ tPair G M96 (sgn 2 1 0) (blkL blk4.1 1) (blkH blk4.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB4 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P10 N10 _ (fl10 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P11 N11 _ (fl11 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 0) (sgn 2 1 0) (SA 1 1 0) (SA 2 1 0) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl10 _, fl11 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 1 0) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 4 1 0) (g1 b5F0.1 1) (g2 b5F0.1 1) ∧ tPair G M96 (sgn 5 1 0) (g1 b5F0.1 2) (g2 b5F0.1 2) ∧ tPair G M96 (sgn 6 1 0) (g1 b5F0.1 3) (g2 b5F0.1 3) ∧ tPair G M96 (sgn 7 1 0) (g1 b5F1.1 0) (g2 b5F1.1 0) ∧ tPair G M96 (sgn 8 1 0) (g1 b5F1.1 1) (g2 b5F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2 := by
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
    have htf := congrArg (fun w => (w).1.2.2.2) (tf_k M k hk1)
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
    tPair G M96 (sgn 0 0 1) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P18 N18 _ (fl18 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl18 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (blkL blk7.1 0) (blkH blk7.1 0) ∧ tPair G M96 (sgn 2 0 1) (blkL blk7.1 1) (blkH blk7.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.1 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P19 N19 _ (fl19 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P20 N20 _ (fl20 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1) (sgn 2 0 1) (SA 1 0 1) (SA 2 0 1) initB7 blk7.1 blk7.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl19 _, fl20 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 0 1) (g1 b8F0.1 0) (g2 b8F0.1 0) ∧ tPair G M96 (sgn 4 0 1) (g1 b8F0.1 1) (g2 b8F0.1 1) ∧ tPair G M96 (sgn 5 0 1) (g1 b8F0.1 2) (g2 b8F0.1 2) ∧ tPair G M96 (sgn 6 0 1) (g1 b8F0.1 3) (g2 b8F0.1 3) ∧ tPair G M96 (sgn 7 0 1) (g1 b8F1.1 0) (g2 b8F1.1 0) ∧ tPair G M96 (sgn 8 0 1) (g1 b8F1.1 1) (g2 b8F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB8 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2 := by
    intro M hM
    dsimp only [initB8, initB8Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 0 1) P21 N21 _ (fl21 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 0 1) P22 N22 _ (fl22 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 0 1) P23 N23 _ (fl23 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 0 1) P24 N24 _ (fl24 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 0 1) P25 N25 _ (fl25 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 0 1) P26 N26 _ (fl26 _)
    exact CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc9 (ZMod M)), z = cast9 (fun x : ℕ => (x : ZMod M)) initB8 ^ k → z.c0.re = sumK G k M (sgn 3 0 1) ∧ z.c0.im = sumK G k M (sgn 4 0 1) ∧ z.c1.re = sumK G k M (sgn 5 0 1) ∧ z.c1.im = sumK G k M (sgn 6 0 1) ∧ z.c2.re = sumK G k M (sgn 7 0 1) ∧ z.c2.im = sumK G k M (sgn 8 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl21 _, fl22 _, fl23 _, fl24 _, fl25 _, fl26 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc9 (ZMod M)) (fun N => q9Ops (natOpsZ N)) (fun M => cast9 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q9Good (natGoodZ hM)) 6 get_Cyc9 initB8 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 6, b8GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc9 v1 i) (get_Cyc9 v2 i) (get_Cyc9 v3 i) (get_Cyc9 v4 i) (get_Cyc9 v5 i) (get_Cyc9 v6 i) (get_Cyc9 v7 i) := fun i hi => by dsimp only [b8GetLW]; rw [b8LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 3 0 1) (SA 3 0 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b8F0.2) (fHi 0 b8F0.2),
    mk (sgn 4 0 1) (SA 4 0 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b8F0.2) (fHi 1 b8F0.2),
    mk (sgn 5 0 1) (SA 5 0 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b8F0.2) (fHi 2 b8F0.2),
    mk (sgn 6 0 1) (SA 6 0 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b8F0.2) (fHi 3 b8F0.2),
    mk (sgn 7 0 1) (SA 7 0 1) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b8F1.2) (fHi 0 b8F1.2),
    mk (sgn 8 0 1) (SA 8 0 1) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b8F1.2) (fHi 1 b8F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk9.1 0) (blkH blk9.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB9 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB9, initB9Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P27 N27 _ (fl27 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB9 blk9.1 blk9.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl27 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (blkL blk10.1 0) (blkH blk10.1 0) ∧ tPair G M96 (sgn 2 1 1) (blkL blk10.1 1) (blkH blk10.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB10 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1 := by
    intro M hM
    dsimp only [initB10, initB10Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P28 N28 _ (fl28 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P29 N29 _ (fl29 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1) (sgn 2 1 1) (SA 1 1 1) (SA 2 1 1) initB10 blk10.1 blk10.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl28 _, fl29 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 3 1 1) (g1 b11F0.1 0) (g2 b11F0.1 0) ∧ tPair G M96 (sgn 4 1 1) (g1 b11F0.1 1) (g2 b11F0.1 1) ∧ tPair G M96 (sgn 5 1 1) (g1 b11F0.1 2) (g2 b11F0.1 2) ∧ tPair G M96 (sgn 6 1 1) (g1 b11F0.1 3) (g2 b11F0.1 3) ∧ tPair G M96 (sgn 7 1 1) (g1 b11F1.1 0) (g2 b11F1.1 0) ∧ tPair G M96 (sgn 8 1 1) (g1 b11F1.1 1) (g2 b11F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast9 (fun x : ℕ => (x : ZMod M)) initB11 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2 := by
    intro M hM
    dsimp only [initB11, initB11Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P30 N30 _ (fl30 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 4 1 1) P31 N31 _ (fl31 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 5 1 1) P32 N32 _ (fl32 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 6 1 1) P33 N33 _ (fl33 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 7 1 1) P34 N34 _ (fl34 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 8 1 1) P35 N35 _ (fl35 _)
    exact CubicAlgebra.ext (QuadraticAlgebra.ext c0 c1) (QuadraticAlgebra.ext c2 c3) (QuadraticAlgebra.ext c4 c5)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc9 (ZMod M)), z = cast9 (fun x : ℕ => (x : ZMod M)) initB11 ^ k → z.c0.re = sumK G k M (sgn 3 1 1) ∧ z.c0.im = sumK G k M (sgn 4 1 1) ∧ z.c1.re = sumK G k M (sgn 5 1 1) ∧ z.c1.im = sumK G k M (sgn 6 1 1) ∧ z.c2.re = sumK G k M (sgn 7 1 1) ∧ z.c2.im = sumK G k M (sgn 8 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl30 _, fl31 _, fl32 _, fl33 _, fl34 _, fl35 _⟩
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
  exact ⟨mk (sgn 3 1 1) (SA 3 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b11F0.2) (fHi 0 b11F0.2),
    mk (sgn 4 1 1) (SA 4 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b11F0.2) (fHi 1 b11F0.2),
    mk (sgn 5 1 1) (SA 5 1 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 2 b11F0.2) (fHi 2 b11F0.2),
    mk (sgn 6 1 1) (SA 6 1 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 3 b11F0.2) (fHi 3 b11F0.2),
    mk (sgn 7 1 1) (SA 7 1 1) _ k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (hlw 4 (by decide)) (fLo 0 b11F1.2) (fHi 0 b11F1.2),
    mk (sgn 8 1 1) (SA 8 1 1) _ k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (hlw 5 (by decide)) (fLo 1 b11F1.2) (fHi 1 b11F1.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 57) (hc : a.Coprime 57) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q57 lastLoV_q57))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q57 lastHiV_q57))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 57 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 57 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |O08DIntegerNode.psi 57 a x - (x : ℝ) / ((57 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 36 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (57 : ℕ).totient = 36 := by decide
  have habs : ∀ k < nodes, |((57 : ℕ).totient : ℤ) * shortLoGen 57 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((57 : ℕ).totient : ℤ) * shortHiGen 57 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 57 36 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((57 : ℕ).totient : ℤ) * shortLoGen 57 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 36 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((57 : ℕ).totient : ℤ) * shortHiGen 57 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 36 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((57 : ℕ).totient : ℤ) * shortLoGen 57 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((57 : ℕ).totient : ℤ) * shortHiGen 57 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, O08DScale17Boxes.Contains
      (boxWith 1 2 57 27 7 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 57 B0 logBin a (4 * (start + k))) (shortHiGen 57 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 57 : ℝ) * O08DIntegerNode.psi 57 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 57) (E := 27) (E0 := 7) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 57 B0 a _).1, (shortBox16_eq 57 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q57
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 57) (E := 27) (E0 := 7) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q57 {a x : ℕ} (ha : a < 57) (hc : a.Coprime 57) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi 57 a x - (x : ℝ) / ((57 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |O08DIntegerNode.psi 57 a x - (x : ℝ) / ((57 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2⟩ := block1_sound hM96
  obtain ⟨hb3, hb4, hb5, hb6, hb7, hb8⟩ := block2_sound hM96
  have hb9 := block3_sound hM96
  obtain ⟨hb10, hb11⟩ := block4_sound hM96
  obtain ⟨hb12, hb13, hb14, hb15, hb16, hb17⟩ := block5_sound hM96
  have hb18 := block6_sound hM96
  obtain ⟨hb19, hb20⟩ := block7_sound hM96
  obtain ⟨hb21, hb22, hb23, hb24, hb25, hb26⟩ := block8_sound hM96
  have hb27 := block9_sound hM96
  obtain ⟨hb28, hb29⟩ := block10_sound hM96
  obtain ⟨hb30, hb31, hb32, hb33, hb34, hb35⟩ := block11_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 4 0 0) l4 h4 → tPair G M96 (sgn 5 0 0) l5 h5 → tPair G M96 (sgn 6 0 0) l6 h6 → tPair G M96 (sgn 7 0 0) l7 h7 → tPair G M96 (sgn 8 0 0) l8 h8 → tPair G M96 (sgn 0 1 0) l9 h9 → tPair G M96 (sgn 1 1 0) l10 h10 → tPair G M96 (sgn 2 1 0) l11 h11 → tPair G M96 (sgn 3 1 0) l12 h12 → tPair G M96 (sgn 4 1 0) l13 h13 → tPair G M96 (sgn 5 1 0) l14 h14 → tPair G M96 (sgn 6 1 0) l15 h15 → tPair G M96 (sgn 7 1 0) l16 h16 → tPair G M96 (sgn 8 1 0) l17 h17 → tPair G M96 (sgn 0 0 1) l18 h18 → tPair G M96 (sgn 1 0 1) l19 h19 → tPair G M96 (sgn 2 0 1) l20 h20 → tPair G M96 (sgn 3 0 1) l21 h21 → tPair G M96 (sgn 4 0 1) l22 h22 → tPair G M96 (sgn 5 0 1) l23 h23 → tPair G M96 (sgn 6 0 1) l24 h24 → tPair G M96 (sgn 7 0 1) l25 h25 → tPair G M96 (sgn 8 0 1) l26 h26 → tPair G M96 (sgn 0 1 1) l27 h27 → tPair G M96 (sgn 1 1 1) l28 h28 → tPair G M96 (sgn 2 1 1) l29 h29 → tPair G M96 (sgn 3 1 1) l30 h30 → tPair G M96 (sgn 4 1 1) l31 h31 → tPair G M96 (sgn 5 1 1) l32 h32 → tPair G M96 (sgn 6 1 1) l33 h33 → tPair G M96 (sgn 7 1 1) l34 h34 → tPair G M96 (sgn 8 1 1) l35 h35 →
      checkAll (buildLinTabS loLineW_q57 lastLoV_q57) (buildLinTabS hiLineW_q57 lastHiV_q57) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩ = true →
      |O08DIntegerNode.psi 57 a x - (x : ℝ) / ((57 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 57 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 57 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩ hM96 ha hc hx10 hx11 linSpec_q57.1 linSpec_q57.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a3.1.trans (fl3 uL).symm)) ((a4.1.trans (fl4 uL).symm))) (QuadraticAlgebra.ext ((a5.1.trans (fl5 uL).symm)) ((a6.1.trans (fl6 uL).symm))) (QuadraticAlgebra.ext ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)))))) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a12.1.trans (fl12 uL).symm)) ((a13.1.trans (fl13 uL).symm))) (QuadraticAlgebra.ext ((a14.1.trans (fl14 uL).symm)) ((a15.1.trans (fl15 uL).symm))) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm))))))) (Prod.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a19.1.trans (fl19 uL).symm)) ((a20.1.trans (fl20 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a21.1.trans (fl21 uL).symm)) ((a22.1.trans (fl22 uL).symm))) (QuadraticAlgebra.ext ((a23.1.trans (fl23 uL).symm)) ((a24.1.trans (fl24 uL).symm))) (QuadraticAlgebra.ext ((a25.1.trans (fl25 uL).symm)) ((a26.1.trans (fl26 uL).symm)))))) (Prod.ext ((a27.1.trans (fl27 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a28.1.trans (fl28 uL).symm)) ((a29.1.trans (fl29 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a30.1.trans (fl30 uL).symm)) ((a31.1.trans (fl31 uL).symm))) (QuadraticAlgebra.ext ((a32.1.trans (fl32 uL).symm)) ((a33.1.trans (fl33 uL).symm))) (QuadraticAlgebra.ext ((a34.1.trans (fl34 uL).symm)) ((a35.1.trans (fl35 uL).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a3.2.trans (fl3 uH).symm)) ((a4.2.trans (fl4 uH).symm))) (QuadraticAlgebra.ext ((a5.2.trans (fl5 uH).symm)) ((a6.2.trans (fl6 uH).symm))) (QuadraticAlgebra.ext ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)))))) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a12.2.trans (fl12 uH).symm)) ((a13.2.trans (fl13 uH).symm))) (QuadraticAlgebra.ext ((a14.2.trans (fl14 uH).symm)) ((a15.2.trans (fl15 uH).symm))) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm))))))) (Prod.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a19.2.trans (fl19 uH).symm)) ((a20.2.trans (fl20 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a21.2.trans (fl21 uH).symm)) ((a22.2.trans (fl22 uH).symm))) (QuadraticAlgebra.ext ((a23.2.trans (fl23 uH).symm)) ((a24.2.trans (fl24 uH).symm))) (QuadraticAlgebra.ext ((a25.2.trans (fl25 uH).symm)) ((a26.2.trans (fl26 uH).symm)))))) (Prod.ext ((a27.2.trans (fl27 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a28.2.trans (fl28 uH).symm)) ((a29.2.trans (fl29 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a30.2.trans (fl30 uH).symm)) ((a31.2.trans (fl31 uH).symm))) (QuadraticAlgebra.ext ((a32.2.trans (fl32 uH).symm)) ((a33.2.trans (fl33 uH).symm))) (QuadraticAlgebra.ext ((a34.2.trans (fl34 uH).symm)) ((a35.2.trans (fl35 uH).symm)))))))) hchk
  exact hwrap (blkL blk0.1 0) (blkL blk1.1 0) (blkL blk1.1 1) (g1 b2F0.1 0) (g1 b2F0.1 1) (g1 b2F0.1 2) (g1 b2F0.1 3) (g1 b2F1.1 0) (g1 b2F1.1 1) (blkL blk3.1 0) (blkL blk4.1 0) (blkL blk4.1 1) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (g1 b5F1.1 0) (g1 b5F1.1 1) (blkL blk6.1 0) (blkL blk7.1 0) (blkL blk7.1 1) (g1 b8F0.1 0) (g1 b8F0.1 1) (g1 b8F0.1 2) (g1 b8F0.1 3) (g1 b8F1.1 0) (g1 b8F1.1 1) (blkL blk9.1 0) (blkL blk10.1 0) (blkL blk10.1 1) (g1 b11F0.1 0) (g1 b11F0.1 1) (g1 b11F0.1 2) (g1 b11F0.1 3) (g1 b11F1.1 0) (g1 b11F1.1 1) (blkH blk0.1 0) (blkH blk1.1 0) (blkH blk1.1 1) (g2 b2F0.1 0) (g2 b2F0.1 1) (g2 b2F0.1 2) (g2 b2F0.1 3) (g2 b2F1.1 0) (g2 b2F1.1 1) (blkH blk3.1 0) (blkH blk4.1 0) (blkH blk4.1 1) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (g2 b5F1.1 0) (g2 b5F1.1 1) (blkH blk6.1 0) (blkH blk7.1 0) (blkH blk7.1 1) (g2 b8F0.1 0) (g2 b8F0.1 1) (g2 b8F0.1 2) (g2 b8F0.1 3) (g2 b8F1.1 0) (g2 b8F1.1 1) (blkH blk9.1 0) (blkH blk10.1 0) (blkH blk10.1 1) (g2 b11F0.1 0) (g2 b11F0.1 1) (g2 b11F0.1 2) (g2 b11F0.1 3) (g2 b11F1.1 0) (g2 b11F1.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hv


end Q57
end
end O08DMod57
