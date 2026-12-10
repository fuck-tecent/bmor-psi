import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.Tree

namespace A27AMod16
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale18Edges A27AModCommon A27AHist18

noncomputable section

/-! ### Shared r=18 S1 4-phase runner & block soundness (reused by Mod16, Mod20, Mod24) -/

def runPS1_18 (x : ℕ) : ℕ × ℕ :=
  bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 natOpsZ lenBits x fun v1 => extK1_0 mLow b1 v1
def runPS2_18 (x : ℕ) : ℕ × PhaseWin18 :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 natOpsZ lenBits x fun v2 t2_3 => (t2_3, extK_0 mLow wm4 b2 2 (len 2) v2)
def runPS3_18 (x t2 : ℕ) : ℕ × PhaseWin18 :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 natOpsZ lenBits x t2 fun v3 t3_5 => (t3_5, extK_0 mLow wm4 b3 3 (len 3) v3)
def runPS4_18 (t2 : ℕ) : ℕ × PhaseWin18 :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 natOpsZ lenBits t2 fun v4 t4_7 => (t4_7, extK_0 mLow wm4 b4 4 (len 4) v4)
def runPS5_18 (t2 t3 : ℕ) : PhaseWin18 :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 natOpsZ lenBits t2 t3 fun v5 => extK_0 mLow wm4 b5 5 (len 5) v5
def runPS67_18 (t3 t4 : ℕ) : PhaseWin18 × PhaseWin18 :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 natOpsZ lenBits t3 t4 fun v6 v7 => (extK_0 mLow wm4 b6 6 (len 6) v6, extK_0 mLow wm4 b7 7 (len 7) v7)

def runPQ1_18 (x : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 (fun N => qiOps (natOpsZ N)) lenBits x fun v1 => (extK1_0 mLow b1 v1.1, extK1_0 mLow b1 v1.2)
def runPQ2_18 (x : ℕ × ℕ) : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 (fun N => qiOps (natOpsZ N)) lenBits x fun v2 t2_3 => (t2_3, (extK_0 mLow wm4 b2 2 (len 2) v2.1, extK_0 mLow wm4 b2 2 (len 2) v2.2))
def runPQ3_18 (x t2 : ℕ × ℕ) : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 (fun N => qiOps (natOpsZ N)) lenBits x t2 fun v3 t3_5 => (t3_5, (extK_0 mLow wm4 b3 3 (len 3) v3.1, extK_0 mLow wm4 b3 3 (len 3) v3.2))
def runPQ4_18 (t2 : ℕ × ℕ) : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 (fun N => qiOps (natOpsZ N)) lenBits t2 fun v4 t4_7 => (t4_7, (extK_0 mLow wm4 b4 4 (len 4) v4.1, extK_0 mLow wm4 b4 4 (len 4) v4.2))
def runPQ5_18 (t2 t3 : ℕ × ℕ) : PhaseWin18 × PhaseWin18 :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 (fun N => qiOps (natOpsZ N)) lenBits t2 t3 fun v5 => (extK_0 mLow wm4 b5 5 (len 5) v5.1, extK_0 mLow wm4 b5 5 (len 5) v5.2)
def runPQ67_18 (t3 t4 : ℕ × ℕ) : (PhaseWin18 × PhaseWin18) × (PhaseWin18 × PhaseWin18) :=
  bindZ mW_ext fun mLow => bindZ mR4_S18 fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 (fun N => qiOps (natOpsZ N)) lenBits t3 t4 fun v6 v7 => ((extK_0 mLow wm4 b6 6 (len 6) v6.1, extK_0 mLow wm4 b6 6 (len 6) v6.2), (extK_0 mLow wm4 b7 7 (len 7) v7.1, extK_0 mLow wm4 b7 7 (len 7) v7.2))

set_option maxRecDepth 65536 in
theorem mkPhasePair0Full18 {q Mn M1 M2 M3 M4 M5 M6 M7 lo hi : ℕ} (G : GroupSpec q)
    (hMn : Mn = 2 ^ (96 * nodes))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    (lw : LeafWin) {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : wOf18 G sgnF 1 M1 z1) (hz2 : wOf18 G sgnF 2 M2 z2) (hz3 : wOf18 G sgnF 3 M3 z3)
    (hz4 : wOf18 G sgnF 4 M4 z4) (hz5 : wOf18 G sgnF 5 M5 z5) (hz6 : wOf18 G sgnF 6 M6 z6) (hz7 : wOf18 G sgnF 7 M7 z7)
    (hlw : lw = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7)
    (hlo : lo = finLo lw) (hhi : hi = finHi lw) :
    tPair G Mn sgnF lo hi := by
  have hfl : ∀ z < 2 ^ (96 * (3 * 2 ^ 16)), fastLetChunks 16 3 0 z = A27AStride4Fast.fastLet 96 z deg 1 0 :=
    fun z hz => fastLetChunks_eq (by decide) hz
  have hlo' : lo = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).1 := by
    rw [hlo]; unfold finLo finishLeafWin; rw [finishLeafWinLoG_eq (by decide) ones96D.2 hfl lw]
  have hhi' : hi = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).2 := by
    rw [hhi]; unfold finHi finishLeafWin; rw [finishLeafWinHiG_eq (by decide) ones96D.2 hfl lw]
  rw [hlw] at hlo' hhi'
  have hfe := finishLeafWin_extract_cast hMn rfl rfl m96D.2 ones96D.2 rfl (ramp96D_eq.trans (by rw [fMasksD.2]))
    (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7
  have hbV : ∀ k, bV k = ones 24 (len k) * 2 ^ 23 := fun _ => rfl
  have wPush : ∀ {k M v : ℕ}, wOf18 G sgnF k M v →
      ((v : ℕ) : ZMod M) = ∑ t ∈ range (len k),
        (∑ c ∈ range G.size, (sgnF c : ZMod M) * ((count q B0 logBin k (G.res c) (k * origin + t) : ℤ) : ZMod M)) * ((2 ^ 24 : ℕ) : ZMod M) ^ t :=
    fun h => h.trans (Finset.sum_congr rfl fun _ _ => congrArg (· * _) (by
      simp only [sgC18, Int.cast_sum, Int.cast_mul]))
  have hcs := coordStep_cast (q := q) (sz := G.size) G.res sgnF hsgn G.res_inj G.res_lt
    hM1 hM2 hM3 hM4 hM5 hM6 hM7 hMn (hbV 1) (hbV 2) (hbV 3) (hbV 4) (hbV 5) (hbV 6) (hbV 7)
    (wPush hz1) (wPush hz2) (wPush hz3) (wPush hz4) (wPush hz5) (wPush hz6) (wPush hz7)
  exact ⟨by rw [hlo']; exact hfe.1.trans hcs.1, by rw [hhi']; exact hfe.2.trans hcs.2⟩

set_option maxRecDepth 65536 in
theorem finish_4phase_coord18 {q Mn M96 M1 M2 M3 M4 M5 M6 M7 : ℕ} (G : GroupSpec q)
    (hMn : Mn = 2 ^ (96 * nodes)) (hM96 : M96 = 2 ^ (96 * ndS18))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    {v1 v2 v3 v4 v5 v6 v7 : ℕ}
    (hz1 : wOf18 G sgnF 1 M1 v1) (hz2 : wOf18 G sgnF 2 M2 v2) (hz3 : wOf18 G sgnF 3 M3 v3) (hz4 : wOf18 G sgnF 4 M4 v4)
    (hz5 : wOf18 G sgnF 5 M5 v5) (hz6 : wOf18 G sgnF 6 M6 v6) (hz7 : wOf18 G sgnF 7 M7 v7)
    (s1 : ℕ × ℕ) (p2 p3 p4 p5 p6 p7 : PhaseWin18)
    (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : ℕ)
    (hs1 : s1 = extK1_0 mW_ext (bV 1) v1)
    (hp2 : p2 = extK_0 mW_ext mR4_S18 (bV 2) 2 (len 2) v2)
    (hp3 : p3 = extK_0 mW_ext mR4_S18 (bV 3) 3 (len 3) v3)
    (hp4 : p4 = extK_0 mW_ext mR4_S18 (bV 4) 4 (len 4) v4)
    (hp5 : p5 = extK_0 mW_ext mR4_S18 (bV 5) 5 (len 5) v5)
    (hp6 : p6 = extK_0 mW_ext mR4_S18 (bV 6) 6 (len 6) v6)
    (hp7 : p7 = extK_0 mW_ext mR4_S18 (bV 7) 7 (len 7) v7)
    (hlo0 : lo0 = finLo (mkPhaseLW0 s1 p2 p3 p4 p5 p6 p7))
    (hhi0 : hi0 = finHi (mkPhaseLW0 s1 p2 p3 p4 p5 p6 p7))
    (hlo1 : lo1 = stepLo18 0 (md (96 * ndS18) lo0) p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hhi1 : hi1 = stepHi18 0 (md (96 * ndS18) hi0) p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hlo2 : lo2 = stepLo18 1 lo1 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hhi2 : hi2 = stepHi18 1 hi1 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hlo3 : lo3 = stepLo18 2 lo2 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hhi3 : hi3 = stepHi18 2 hi2 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase) :
    tPair G Mn sgnF lo0 hi0 ∧ pPair18 G M96 0 sgnF (md (96 * ndS18) lo0) (md (96 * ndS18) hi0) ∧ pPair18 G M96 1 sgnF lo1 hi1 ∧ pPair18 G M96 2 sgnF lo2 hi2 ∧ pPair18 G M96 3 sgnF lo3 hi3 := by
  have hlw0 : mkPhaseLW0 s1 p2 p3 p4 p5 p6 p7 =
      extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) v1 v2 v3 v4 v5 v6 v7 := by
    rw [hs1, hp2, hp3, hp4, hp5, hp6, hp7]; exact mkPhaseLW0_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hp2, hp3, hp4, hp5, hp6, hp7] at hlo1 hhi1 hlo2 hhi2 hlo3 hhi3
  have ht0 := mkPhasePair0Full18 G hMn hM1 hM2 hM3 hM4 hM5 hM6 hM7 sgnF hsgn _ hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlw0 hlo0 hhi0
  have hp0 : pPair18 G M96 0 sgnF (md (96 * ndS18) lo0) (md (96 * ndS18) hi0) :=
    ⟨cast_zmod_ndS_gen (ndS := ndS18) (nodes := nodes) (by decide) hM96 hMn (fun c i => shortLoGen q B0 logBin (G.res c) (4 * (start + i))) sgnF ht0.1,
     cast_zmod_ndS_gen (ndS := ndS18) (nodes := nodes) (by decide) hM96 hMn (fun c i => shortHiGen q B0 logBin (G.res c) (4 * (start + i))) sgnF ht0.2⟩
  have hp1 : pPair18 G M96 1 sgnF lo1 hi1 :=
    ⟨stepLo18_sound G (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp0.1 hz2 hz3 hz4 hz5 hz6 hz7 hlo1,
     stepHi18_sound G (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp0.2 hz2 hz3 hz4 hz5 hz6 hz7 hhi1⟩
  have hp2 : pPair18 G M96 2 sgnF lo2 hi2 :=
    ⟨stepLo18_sound G (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp1.1 hz2 hz3 hz4 hz5 hz6 hz7 hlo2,
     stepHi18_sound G (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp1.2 hz2 hz3 hz4 hz5 hz6 hz7 hhi2⟩
  have hp3 : pPair18 G M96 3 sgnF lo3 hi3 :=
    ⟨stepLo18_sound G (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp2.1 hz2 hz3 hz4 hz5 hz6 hz7 hlo3,
     stepHi18_sound G (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp2.2 hz2 hz3 hz4 hz5 hz6 hz7 hhi3⟩
  exact ⟨ht0, hp0, hp1, hp2, hp3⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem blk_phase_sound_S18 {q Mn M96 : ℕ} (G : GroupSpec q) (hMn : Mn = 2 ^ (96 * nodes)) (hM96 : M96 = 2 ^ (96 * ndS18))
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1) (x : ℕ)
    (s1 : ℕ × ℕ) (s2 s3 s4 : ℕ × PhaseWin18) (s5 : PhaseWin18) (s67 : PhaseWin18 × PhaseWin18)
    (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : ℕ)
    (hs1 : s1 = runPS1_18 x) (hs2 : s2 = runPS2_18 x) (hs3 : s3 = runPS3_18 x s2.1)
    (hs4 : s4 = runPS4_18 s2.1) (hs5 : s5 = runPS5_18 s2.1 s3.1) (hs67 : s67 = runPS67_18 s3.1 s4.1)
    (hlo0 : lo0 = finLo (mkPhaseLW0 s1 s2.2 s3.2 s4.2 s5 s67.1 s67.2))
    (hhi0 : hi0 = finHi (mkPhaseLW0 s1 s2.2 s3.2 s4.2 s5 s67.1 s67.2))
    (hlo1 : lo1 = stepLo18 0 (md (96 * ndS18) lo0) s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hhi1 : hi1 = stepHi18 0 (md (96 * ndS18) hi0) s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hlo2 : lo2 = stepLo18 1 lo1 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hhi2 : hi2 = stepHi18 1 hi1 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hlo3 : lo3 = stepLo18 2 lo2 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hhi3 : hi3 = stepHi18 2 hi2 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((x : ℕ) : ZMod M) ^ k =
      ∑ c ∈ range G.size, (sgnF c : ZMod M) * (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)) :
    tPair G Mn sgnF lo0 hi0 ∧ pPair18 G M96 0 sgnF (md (96 * ndS18) lo0) (md (96 * ndS18) hi0) ∧ pPair18 G M96 1 sgnF lo1 hi1 ∧ pPair18 G M96 2 sgnF lo2 hi2 ∧ pPair18 G M96 3 sgnF lo3 hi3 := by
  unfold runPS1_18 at hs1; unfold runPS2_18 at hs2; unfold runPS3_18 at hs3; unfold runPS4_18 at hs4; unfold runPS5_18 at hs5; unfold runPS67_18 at hs67
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  simp only [bindZ_eq] at hs1 hs2 hs3 hs4 hs5 hs67
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits (fun N M hM => natGoodZ hM) x hM1 _
  rw [he1, shl23_eq] at hs1
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x hM2 _
  rw [he2, shl23_eq] at hs2
  have ht2eq : s2.1 = t2_3 := congrArg Prod.fst hs2
  have hp2eq : s2.2 = extK_0 mW_ext mR4_S18 (bV 2) 2 (len 2) v2 := congrArg Prod.snd hs2
  rw [ht2eq] at hs3 hs4 hs5
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t2_3 ht2 hM3 _
  rw [he3, shl23_eq] at hs3
  have ht3eq : s3.1 = t3_5 := congrArg Prod.fst hs3
  have hp3eq : s3.2 = extK_0 mW_ext mR4_S18 (bV 3) 3 (len 3) v3 := congrArg Prod.snd hs3
  rw [ht3eq] at hs5 hs67
  obtain ⟨v4, t4_7, hc4, ht4, he4⟩ := step4_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t2_3 ht2 hM4 _
  rw [he4, shl23_eq] at hs4
  have ht4eq : s4.1 = t4_7 := congrArg Prod.fst hs4
  have hp4eq : s4.2 = extK_0 mW_ext mR4_S18 (bV 4) 4 (len 4) v4 := congrArg Prod.snd hs4
  rw [ht4eq] at hs67
  obtain ⟨v5, hc5, he5⟩ := step5_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t2_3 t3_5 ht2 ht3 hM5 _
  rw [he5, shl23_eq] at hs5
  obtain ⟨v6, v7, hc6, hc7, he67⟩ := step67_ex_poly (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t3_5 t4_7 ht3 ht4 hM6 hM7
  rw [he67, ones_shiftRight (by decide : len 7 ≤ len 6), shl23_eq] at hs67
  have hp6eq : s67.1 = extK_0 mW_ext mR4_S18 (bV 6) 6 (len 6) v6 := congrArg Prod.fst hs67
  have hp7eq : s67.2 = extK_0 mW_ext mR4_S18 (bV 7) 7 (len 7) v7 := congrArg Prod.snd hs67
  have hzk : ∀ (k M z : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ((z : ℕ) : ZMod M) = ((x : ℕ) : ZMod M) ^ k → wOf18 G sgnF k M z := fun k M z hk1 _hk7 hMk hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    dsimp only [wOf18, sgC18]; rw [hz, hpow k M hk1 hM]
    exact (eval_sum_cast G sgnF k hMk).trans (by apply Finset.sum_congr rfl; intro t _; congr 1; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast])
  exact finish_4phase_coord18 G hMn hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 sgnF hsgn
    (hzk 1 M1 v1 (by decide) (by decide) hM1 hc1) (hzk 2 M2 v2 (by decide) (by decide) hM2 hc2)
    (hzk 3 M3 v3 (by decide) (by decide) hM3 hc3) (hzk 4 M4 v4 (by decide) (by decide) hM4 hc4)
    (hzk 5 M5 v5 (by decide) (by decide) hM5 hc5) (hzk 6 M6 v6 (by decide) (by decide) hM6 hc6)
    (hzk 7 M7 v7 (by decide) (by decide) hM7 hc7)
    s1 s2.2 s3.2 s4.2 s5 s67.1 s67.2 lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3
    hs1 hp2eq hp3eq hp4eq hs5 hp6eq hp7eq hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 hlo3 hhi3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem blk_phase_sound_Qi18 {q Mn M96 : ℕ} (G : GroupSpec q) (hMn : Mn = 2 ^ (96 * nodes)) (hM96 : M96 = 2 ^ (96 * ndS18))
    (sgn0 sgn1 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1) (hsgn1 : ∀ c < G.size, |sgn1 c| ≤ 1) (x : ℕ × ℕ)
    (s1 : (ℕ × ℕ) × (ℕ × ℕ)) (s2 s3 s4 : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18)) (s5 : PhaseWin18 × PhaseWin18) (s67 : (PhaseWin18 × PhaseWin18) × (PhaseWin18 × PhaseWin18))
    (lo00 hi00 lo01 hi01 lo02 hi02 lo03 hi03 lo10 hi10 lo11 hi11 lo12 hi12 lo13 hi13 : ℕ)
    (hs1 : s1 = runPQ1_18 x) (hs2 : s2 = runPQ2_18 x) (hs3 : s3 = runPQ3_18 x s2.1)
    (hs4 : s4 = runPQ4_18 s2.1) (hs5 : s5 = runPQ5_18 s2.1 s3.1) (hs67 : s67 = runPQ67_18 s3.1 s4.1)
    (hlo00 : lo00 = finLo (mkPhaseLW0 s1.1 s2.2.1 s3.2.1 s4.2.1 s5.1 s67.1.1 s67.2.1))
    (hhi00 : hi00 = finHi (mkPhaseLW0 s1.1 s2.2.1 s3.2.1 s4.2.1 s5.1 s67.1.1 s67.2.1))
    (hlo01 : lo01 = stepLo18 0 (md (96 * ndS18) lo00) s2.2.1.wBase s3.2.1.wBase s4.2.1.wBase s5.1.wBase s67.1.1.wBase s67.2.1.wBase)
    (hhi01 : hi01 = stepHi18 0 (md (96 * ndS18) hi00) s2.2.1.wBase s3.2.1.wBase s4.2.1.wBase s5.1.wBase s67.1.1.wBase s67.2.1.wBase)
    (hlo02 : lo02 = stepLo18 1 lo01 s2.2.1.wBase s3.2.1.wBase s4.2.1.wBase s5.1.wBase s67.1.1.wBase s67.2.1.wBase)
    (hhi02 : hi02 = stepHi18 1 hi01 s2.2.1.wBase s3.2.1.wBase s4.2.1.wBase s5.1.wBase s67.1.1.wBase s67.2.1.wBase)
    (hlo03 : lo03 = stepLo18 2 lo02 s2.2.1.wBase s3.2.1.wBase s4.2.1.wBase s5.1.wBase s67.1.1.wBase s67.2.1.wBase)
    (hhi03 : hi03 = stepHi18 2 hi02 s2.2.1.wBase s3.2.1.wBase s4.2.1.wBase s5.1.wBase s67.1.1.wBase s67.2.1.wBase)
    (hlo10 : lo10 = finLo (mkPhaseLW0 s1.2 s2.2.2 s3.2.2 s4.2.2 s5.2 s67.1.2 s67.2.2))
    (hhi10 : hi10 = finHi (mkPhaseLW0 s1.2 s2.2.2 s3.2.2 s4.2.2 s5.2 s67.1.2 s67.2.2))
    (hlo11 : lo11 = stepLo18 0 (md (96 * ndS18) lo10) s2.2.2.wBase s3.2.2.wBase s4.2.2.wBase s5.2.wBase s67.1.2.wBase s67.2.2.wBase)
    (hhi11 : hi11 = stepHi18 0 (md (96 * ndS18) hi10) s2.2.2.wBase s3.2.2.wBase s4.2.2.wBase s5.2.wBase s67.1.2.wBase s67.2.2.wBase)
    (hlo12 : lo12 = stepLo18 1 lo11 s2.2.2.wBase s3.2.2.wBase s4.2.2.wBase s5.2.wBase s67.1.2.wBase s67.2.2.wBase)
    (hhi12 : hi12 = stepHi18 1 hi11 s2.2.2.wBase s3.2.2.wBase s4.2.2.wBase s5.2.wBase s67.1.2.wBase s67.2.2.wBase)
    (hlo13 : lo13 = stepLo18 2 lo12 s2.2.2.wBase s3.2.2.wBase s4.2.2.wBase s5.2.wBase s67.1.2.wBase s67.2.2.wBase)
    (hhi13 : hi13 = stepHi18 2 hi12 s2.2.2.wBase s3.2.2.wBase s4.2.2.wBase s5.2.wBase s67.1.2.wBase s67.2.2.wBase)
    (hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) →
      (castI (fun z : ℕ => (z : ZMod M)) x ^ k).re = ∑ c ∈ range G.size, (sgn0 c : ZMod M) * (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M) ∧
      (castI (fun z : ℕ => (z : ZMod M)) x ^ k).im = ∑ c ∈ range G.size, (sgn1 c : ZMod M) * (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)) :
    (tPair G Mn sgn0 lo00 hi00 ∧ pPair18 G M96 0 sgn0 (md (96 * ndS18) lo00) (md (96 * ndS18) hi00) ∧ pPair18 G M96 1 sgn0 lo01 hi01 ∧ pPair18 G M96 2 sgn0 lo02 hi02 ∧ pPair18 G M96 3 sgn0 lo03 hi03) ∧
    (tPair G Mn sgn1 lo10 hi10 ∧ pPair18 G M96 0 sgn1 (md (96 * ndS18) lo10) (md (96 * ndS18) hi10) ∧ pPair18 G M96 1 sgn1 lo11 hi11 ∧ pPair18 G M96 2 sgn1 lo12 hi12 ∧ pPair18 G M96 3 sgn1 lo13 hi13) := by
  unfold runPQ1_18 at hs1; unfold runPQ2_18 at hs2; unfold runPQ3_18 at hs3; unfold runPQ4_18 at hs4; unfold runPQ5_18 at hs5; unfold runPQ67_18 at hs67
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  simp only [bindZ_eq] at hs1 hs2 hs3 hs4 hs5 hs67
  let o := fun N => qiOps (natOpsZ N)
  let c := fun M => castI (fun z : ℕ => (z : ZMod M))
  have hg : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M) := fun _ _ hM => qiGood (natGoodZ hM)
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := fun M => Qi (ZMod M)) o c lenBits hg x hM1 _
  rw [he1, shl23_eq] at hs1
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := fun M => Qi (ZMod M)) o c lenBits dec7_lenBits hg x hM2 _
  rw [he2, shl23_eq] at hs2
  have ht2eq : s2.1 = t2_3 := congrArg Prod.fst hs2
  have hp2eq : s2.2 = (extK_0 mW_ext mR4_S18 (bV 2) 2 (len 2) v2.1, extK_0 mW_ext mR4_S18 (bV 2) 2 (len 2) v2.2) := congrArg Prod.snd hs2
  rw [ht2eq] at hs3 hs4 hs5
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := fun M => Qi (ZMod M)) o c lenBits dec7_lenBits hg x t2_3 ht2 hM3 _
  rw [he3, shl23_eq] at hs3
  have ht3eq : s3.1 = t3_5 := congrArg Prod.fst hs3
  have hp3eq : s3.2 = (extK_0 mW_ext mR4_S18 (bV 3) 3 (len 3) v3.1, extK_0 mW_ext mR4_S18 (bV 3) 3 (len 3) v3.2) := congrArg Prod.snd hs3
  rw [ht3eq] at hs5 hs67
  obtain ⟨v4, t4_7, hc4, ht4, he4⟩ := step4_ex (Y := fun M => Qi (ZMod M)) o c lenBits dec7_lenBits hg x t2_3 ht2 hM4 _
  rw [he4, shl23_eq] at hs4
  have ht4eq : s4.1 = t4_7 := congrArg Prod.fst hs4
  have hp4eq : s4.2 = (extK_0 mW_ext mR4_S18 (bV 4) 4 (len 4) v4.1, extK_0 mW_ext mR4_S18 (bV 4) 4 (len 4) v4.2) := congrArg Prod.snd hs4
  rw [ht4eq] at hs67
  obtain ⟨v5, hc5, he5⟩ := step5_ex (Y := fun M => Qi (ZMod M)) o c lenBits dec7_lenBits hg x t2_3 t3_5 ht2 ht3 hM5 _
  rw [he5, shl23_eq] at hs5
  obtain ⟨v6, v7, hc6, hc7, he67⟩ := step67_ex_poly (Y := fun M => Qi (ZMod M)) o c lenBits dec7_lenBits hg x t3_5 t4_7 ht3 ht4 hM6 hM7
  rw [he67, ones_shiftRight (by decide : len 7 ≤ len 6), shl23_eq] at hs67
  have hp6eq : s67.1 = (extK_0 mW_ext mR4_S18 (bV 6) 6 (len 6) v6.1, extK_0 mW_ext mR4_S18 (bV 6) 6 (len 6) v6.2) := congrArg Prod.fst hs67
  have hp7eq : s67.2 = (extK_0 mW_ext mR4_S18 (bV 7) 7 (len 7) v7.1, extK_0 mW_ext mR4_S18 (bV 7) 7 (len 7) v7.2) := congrArg Prod.snd hs67
  have hzk : ∀ (k M : ℕ) (v : ℕ × ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → castI (fun z : ℕ => (z : ZMod M)) v = castI (fun z : ℕ => (z : ZMod M)) x ^ k → wOf18 G sgn0 k M v.1 ∧ wOf18 G sgn1 k M v.2 := fun k M v hk1 _hk7 hMk hv => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    have hre : ((v.1 : ℕ) : ZMod M) = (castI (fun z : ℕ => (z : ZMod M)) x ^ k).re := congrArg QuadraticAlgebra.re hv
    have him : ((v.2 : ℕ) : ZMod M) = (castI (fun z : ℕ => (z : ZMod M)) x ^ k).im := congrArg QuadraticAlgebra.im hv
    constructor
    · dsimp only [wOf18, sgC18]; rw [hre, (hpow k M hk1 hM).1]
      exact (eval_sum_cast G sgn0 k hMk).trans (by apply Finset.sum_congr rfl; intro t _; congr 1; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast])
    · dsimp only [wOf18, sgC18]; rw [him, (hpow k M hk1 hM).2]
      exact (eval_sum_cast G sgn1 k hMk).trans (by apply Finset.sum_congr rfl; intro t _; congr 1; simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast])
  have z1 := hzk 1 M1 v1 (by decide) (by decide) hM1 hc1
  have z2 := hzk 2 M2 v2 (by decide) (by decide) hM2 hc2
  have z3 := hzk 3 M3 v3 (by decide) (by decide) hM3 hc3
  have z4 := hzk 4 M4 v4 (by decide) (by decide) hM4 hc4
  have z5 := hzk 5 M5 v5 (by decide) (by decide) hM5 hc5
  have z6 := hzk 6 M6 v6 (by decide) (by decide) hM6 hc6
  have z7 := hzk 7 M7 v7 (by decide) (by decide) hM7 hc7
  exact ⟨finish_4phase_coord18 G hMn hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 sgn0 hsgn0 z1.1 z2.1 z3.1 z4.1 z5.1 z6.1 z7.1
      s1.1 s2.2.1 s3.2.1 s4.2.1 s5.1 s67.1.1 s67.2.1 lo00 hi00 lo01 hi01 lo02 hi02 lo03 hi03
      (congrArg Prod.fst hs1) (congrArg Prod.fst hp2eq) (congrArg Prod.fst hp3eq) (congrArg Prod.fst hp4eq) (congrArg Prod.fst hs5) (congrArg Prod.fst hp6eq) (congrArg Prod.fst hp7eq)
      hlo00 hhi00 hlo01 hhi01 hlo02 hhi02 hlo03 hhi03,
    finish_4phase_coord18 G hMn hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 sgn1 hsgn1 z1.2 z2.2 z3.2 z4.2 z5.2 z6.2 z7.2
      s1.2 s2.2.2 s3.2.2 s4.2.2 s5.2 s67.1.2 s67.2.2 lo10 hi10 lo11 hi11 lo12 hi12 lo13 hi13
      (congrArg Prod.snd hs1) (congrArg Prod.snd hp2eq) (congrArg Prod.snd hp3eq) (congrArg Prod.snd hp4eq) (congrArg Prod.snd hs5) (congrArg Prod.snd hp6eq) (congrArg Prod.snd hp7eq)
      hlo10 hhi10 hlo11 hhi11 hlo12 hhi12 hlo13 hhi13⟩

theorem shortBox_abs_phase18 {q phi : ℕ} (hphi : q.totient = phi)
    (hfit_all : (phi : ℤ) * (1089 * (((4 * (start + ndS18) + 4) * (4 * (start + ndS18) + 10) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < ndS18) (a : ℕ) :
    |(q.totient : ℤ) * shortLoGen q B0 logBin a (4 * (start + i) + r)| < (2 ^ 86 : ℤ) ∧
    |(q.totient : ℤ) * shortHiGen q B0 logBin a (4 * (start + i) + r)| < (2 ^ 86 : ℤ) := by
  rw [hphi]
  have hfit_i : (phi : ℤ) * (1089 * (((4 * (start + i) + r + 1) * (4 * (start + i) + r + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by
    have hm : (4 * (start + i) + r + 1) * (4 * (start + i) + r + 7) * capVal ≤ (4 * (start + ndS18) + 4) * (4 * (start + ndS18) + 10) * capVal :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hmz : (((4 * (start + i) + r + 1) * (4 * (start + i) + r + 7) * capVal : ℕ) : ℤ) ≤ (((4 * (start + ndS18) + 4) * (4 * (start + ndS18) + 10) * capVal : ℕ) : ℤ) := by exact_mod_cast hm
    have hphi_nn : (0 : ℤ) ≤ phi := Int.natCast_nonneg phi
    nlinarith
  apply shortBox_abs_of_scalar logBin hfit_i atom_ge_origin
  intro m hm1 hm7 t ht
  by_cases h1 : m = 1
  · subst h1
    by_cases hlt : t < len 1
    · exact scalar_cap 1 (by decide) (by decide) t hlt
    · rw [sp_coeff, count_shift logBin atom_ge_origin, Nat.one_mul,
          count_zero_of_gt logBin atom_le_topBin (by simp only [len, origin, topBin] at hlt ⊢; omega)]
      decide
  · have hlt : t < len m := by
      interval_cases m
      · exact absurd rfl h1
      all_goals (simp only [len, start, ndS18, origin] at hi ht ⊢; omega)
    exact scalar_cap m hm1 hm7 t hlt

end
end A27AMod16
