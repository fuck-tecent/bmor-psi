import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.BanksA
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D06
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod16Run

namespace A27AMod16
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale18Edges A27AModCommon A27AHist18

noncomputable section
deriving instance DecidableEq for PhaseWin18
private abbrev sqE := @A27AModCommon.seqN_eq

def res32List : List ℕ := [1, 5, 25, 29, 17, 21, 9, 13, 31, 27, 7, 3, 15, 11, 23, 19]
def slotIdx32 : List ℕ := [0, 2, 12, 14, 8, 10, 4, 6, 15, 13, 3, 1, 7, 5, 11, 9]
noncomputable def er32_at : ℕ → ℕ
  | 0 => er32_0.1
  | 1 => er32_1.1
  | 2 => er32_2.1
  | 3 => er32_3.1
  | 4 => er32_4.1
  | 5 => er32_5.1
  | 6 => er32_6.1
  | 7 => er32_7.1
  | 8 => er32_8.1
  | 9 => er32_9.1
  | 10 => er32_10.1
  | 11 => er32_11.1
  | 12 => er32_12.1
  | 13 => er32_13.1
  | 14 => er32_14.1
  | 15 => er32_15.1
  | _ => 0
private theorem er32_at_raw : ∀ (c : ℕ), c < 16 → er32_at c = expRowA (slotIdx32.getD c 0) := fun c hc => match c, hc with | 0, _ => er32_0.2 | 1, _ => er32_1.2 | 2, _ => er32_2.2 | 3, _ => er32_3.2 | 4, _ => er32_4.2 | 5, _ => er32_5.2 | 6, _ => er32_6.2 | 7, _ => er32_7.2 | 8, _ => er32_8.2 | 9, _ => er32_9.2 | 10, _ => er32_10.2 | 11, _ => er32_11.2 | 12, _ => er32_12.2 | 13, _ => er32_13.2 | 14, _ => er32_14.2 | 15, _ => er32_15.2 | _ + 16, h => absurd h (by omega)
set_option maxRecDepth 65536 in
theorem er32_packed (c : ℕ) (hc : c < 16) :
    er32_at c = packed 24 n1 (fun i => count 32 B0 logBin 1 (res32List.getD c 0) (origin + i)) := by
  rw [er32_at_raw c hc]
  have h1 : allRange 6 16 0 (fun j => decide (slotIdx32.getD j 0 < unitSlotsA.length ∧ unitSlotsA.getD (slotIdx32.getD j 0) 0 = 0 + res32List.getD j 0 ∧ res32List.getD j 0 < 32)) = true := by decide
  have hm := (allRange_eq 6 16 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowA_eq_packed (slotIdx32.getD c 0) 32 0 (res32List.getD c 0) hm.1 hm.2.1 hm.2.2 (fun s sz => slotVal_q32 s sz _ hm.2.2)

private def loLineW_q16 : ℕ := A27AModData.loLineW_q16
private def hiLineW_q16 : ℕ := A27AModData.hiLineW_q16
private def lastLo0_q16 : ℕ := 77371236979154019098452151
private def lastHi0_q16 : ℕ := 77371236981143649652438124
private def lastLo1_q16 : ℕ := 77371236979102815775207911
private def lastHi1_q16 : ℕ := 77371236981106026680443704

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkLast_ok : S1_chkLastS 1 1 29 6 8 regW39 lastLo0_q16 lastHi0_q16 lastLo1_q16 lastHi1_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_0 : S1_chkChunkS 7 74 0 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_1 : S1_chkChunkS 7 74 74 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_2 : S1_chkChunkS 7 74 148 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_3 : S1_chkChunkS 7 74 222 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_4 : S1_chkChunkS 7 74 296 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_5 : S1_chkChunkS 7 74 370 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_6 : S1_chkChunkS 7 74 444 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_7 : S1_chkChunkS 7 74 518 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_8 : S1_chkChunkS 7 74 592 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_9 : S1_chkChunkS 7 74 666 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_10 : S1_chkChunkS 7 74 740 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_11 : S1_chkChunkS 7 74 814 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_12 : S1_chkChunkS 7 74 888 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_13 : S1_chkChunkS 7 74 962 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_14 : S1_chkChunkS 7 74 1036 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev S1_chkBlk_15 : S1_chkChunkS 7 69 1110 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 = true := by decide +kernel

private theorem S1_chkBlk_all : ∀ b < S1_nBlks, S1_chkBlkS 1 1 29 6 8 regW39 loLineW_q16 hiLineW_q16 b = true := by
  intro b hb; dsimp only [S1_nBlks] at hb
  by_cases h0 : b < 74
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_2 b (by omega) (by omega)
  by_cases h3 : b < 296
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_3 b (by omega) (by omega)
  by_cases h4 : b < 370
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_4 b (by omega) (by omega)
  by_cases h5 : b < 444
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_5 b (by omega) (by omega)
  by_cases h6 : b < 518
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_6 b (by omega) (by omega)
  by_cases h7 : b < 592
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_7 b (by omega) (by omega)
  by_cases h8 : b < 666
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_8 b (by omega) (by omega)
  by_cases h9 : b < 740
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_9 b (by omega) (by omega)
  by_cases h10 : b < 814
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_10 b (by omega) (by omega)
  by_cases h11 : b < 888
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_11 b (by omega) (by omega)
  by_cases h12 : b < 962
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_12 b (by omega) (by omega)
  by_cases h13 : b < 1036
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_13 b (by omega) (by omega)
  by_cases h14 : b < 1110
  · exact S1_chkChunkS_elim (by decide) S1_chkBlk_14 b (by omega) (by omega)
  exact S1_chkChunkS_elim (by decide) S1_chkBlk_15 b (by omega) (by omega)

private theorem linSpec_q16 : S1_LinSpec 16 29 6 loLineW_q16 hiLineW_q16 lastLo0_q16 lastHi0_q16 lastLo1_q16 lastHi1_q16 (fun k => (allNonzeroDivs B0 (nodeX1 k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX1 k))) (fun k => (center B0 (nodeX1 k)).lo) (fun k => (center B0 (nodeX1 k)).hi) :=
  S1_linSpecS (q := 16) (qMulV := 1) (cMulV := 1) (E := 29) (E0 := 6) (phi := 8)
    (regW := regW39) (loLineW := loLineW_q16) (hiLineW := hiLineW_q16) (lastLo0 := lastLo0_q16) (lastHi0 := lastHi0_q16) (lastLo1 := lastLo1_q16) (lastHi1 := lastHi1_q16)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX1 k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX1 k))) (ceLoF := fun k => (center B0 (nodeX1 k)).lo) (ceHiF := fun k => (center B0 (nodeX1 k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX1 i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX1 i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX1 i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX1 i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    S1_chkBlk_all S1_chkLast_ok

namespace Q16

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 16
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 3 11 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 5 13 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 7 7 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 11 3 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 13 5 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 17 1 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 19 11 rank6Q
private def rank8Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 16 23 7 rank7Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 48 14 16 240240 [3, 5, 7, 11, 13] 5760 852240 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 16) (t : ℝ) :
    A27ADensity.points 16 (8 * A27ALogShort.wheel) a t = A27ADensity.points 16 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 8 ∣ 16)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 16 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (16 : ℕ).totient)) (29 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 16 16 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 16 48 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 16 240 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 16 1680 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 16 18480 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 16 240240 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have hb0 : A27ADensity.ErrorBound 16 240240 ((5760 : ℝ) / 240240) ((852240 : ℝ) / 240240) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h5
      (fastScanW_sound (W := 48) (d := 14) (ps := [3, 5, 7, 11, 13]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 240240)
    (by decide : (17 : ℕ).Coprime 16) (by decide +kernel : A27ADensity.Invertible 16 17) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 4084080)
    (by decide : (19 : ℕ).Coprime 16) (by decide +kernel : A27ADensity.Invertible 16 19) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 77597520)
    (by decide : (23 : ℕ).Coprime 16) (by decide +kernel : A27ADensity.Invertible 16 23) hb2
  have hW : 77597520 * 23 = 8 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (16 : ℕ).totient = 8 := by decide
  have hrho : ((5760 : ℝ) / 240240) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (16 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((852240 : ℝ) / 240240)))) ≤ (29 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 16).all fun a => !decide (a.Coprime 16) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 8) : ℕ) : ℤ) * (rank8Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 6 * (A27ALogShort.wheel * 8))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 16 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (16 : ℕ).totient)) (6 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 16 16 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 16 48 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 16 240 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 16 1680 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 16 18480 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 16 240240 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 16 4084080 rank6Q :=
    A27AEndpointRank.extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 16 77597520 rank7Q :=
    A27AEndpointRank.extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have h8 : A27AEndpointRank.RankCorrect 16 1784742960 rank8Q :=
    A27AEndpointRank.extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h7
  have hW : 1784742960 = 8 * A27ALogShort.wheel := by decide
  rw [hW] at h8
  have hrw : A27AEndpointRank.RankCorrect 16 A27ALogShort.wheel rank8Q := fun a ha hc n => by
    have h := h8 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 8)) (E0 := 6) (by decide) hrw ep_ok
  have hphi : (16 : ℕ).totient = 8 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

abbrev ndS : ℕ := ndS18
def resList : List ℕ := [1, 5, 9, 13, 15, 11, 7, 3]
def dlList : List ℕ := [0, 0, 0, 7, 0, 1, 0, 6, 0, 2, 0, 5, 0, 3, 0, 4]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 4 + b % 4) % 4) + 4 * ((a / 4 + b / 4) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 4 (cdivP 2 ((fun _ _ => 0)))
private abbrev Out (S : Type) [CommRing S] := T2 (T4 (S))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage4 _) (comp (stage2 _) (unitTf (Out S)))
def sgn (a0 a1 c : ℕ) : ℤ := e4 a0 (c % 4) * e2 a1 (c / 4)
private theorem sgn_abs (a0 a1 c : ℕ) (h0 : a0 < 4) (h1 : a1 < 2) (hc : c < 8) :
    |sgn a0 a1 c| ≤ 1 := by
  unfold sgn
  have h0' : |e4 a0 (c % 4)| ≤ 1 := e4_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 (c / 4)| ≤ 1 := e2_abs a1 h1 _ (by omega)
  rw [abs_mul]; nlinarith [abs_nonneg (e4 a0 (c % 4))]
private noncomputable def rowExp : ℕ → ℕ
  | 0 => Nat.add (er32_0.1) (er32_4.1)
  | 1 => Nat.add (er32_1.1) (er32_5.1)
  | 2 => Nat.add (er32_2.1) (er32_6.1)
  | 3 => Nat.add (er32_3.1) (er32_7.1)
  | 4 => Nat.add (er32_8.1) (er32_12.1)
  | 5 => Nat.add (er32_9.1) (er32_13.1)
  | 6 => Nat.add (er32_10.1) (er32_14.1)
  | 7 => Nat.add (er32_11.1) (er32_15.1)
  | _ => 0

private structure OutN where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  ((((x.f0 : ℕ) : ZMod M96), (((x.f1 : ℕ) : ZMod M96), ⟨((x.f2 : ℕ) : ZMod M96), ((x.f3 : ℕ) : ZMod M96)⟩)), (((x.f4 : ℕ) : ZMod M96), (((x.f5 : ℕ) : ZMod M96), ⟨((x.f6 : ℕ) : ZMod M96), ((x.f7 : ℕ) : ZMod M96)⟩)))

private def E2_invOutP (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * ndS18) a b
private def invInner_invOutP (y0 y1 y2 y3 j : ℕ) : ℕ :=
  if j = 0 then Nat.add (Nat.add (y0) (y1)) (Nat.mul 2 (y2)) else if j = 1 then Nat.add (sb (96 * ndS18) (y0) (y1)) (Nat.mul 2 (y3)) else if j = 2 then sb (96 * ndS18) (Nat.add (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * ndS18) (sb (96 * ndS18) (y0) (y1)) (Nat.mul 2 (y3))

private def invOutP (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 4; let j1 := c / 4
  bindZ ((E2_invOutP j1 x.f0 x.f4)) fun y0 =>
  bindZ ((E2_invOutP j1 x.f1 x.f5)) fun y1 =>
  bindZ ((E2_invOutP j1 x.f2 x.f6)) fun y2 =>
  bindZ ((E2_invOutP j1 x.f3 x.f7)) fun y3 =>
  invInner_invOutP y0 y1 y2 y3 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOutP_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * ndS18)) (y0 y1 y2 y3 j : ℕ) (hj : j < 4) :
    ((invInner_invOutP y0 y1 y2 y3 j : ℕ) : ZMod M96) = (stage4 (ZMod M96)).inv ((y0 : ZMod M96), ((y1 : ZMod M96), ⟨(y2 : ZMod M96), (y3 : ZMod M96)⟩)) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOutP stage4
  simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
private theorem invOutP_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * ndS18)) (x : OutN) (c : ℕ) (hc : c < 8) :
    ((invOutP x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 4 < 4 := Nat.mod_lt c (by decide)
  have hj1 : c / 4 < 2 := by omega
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOutP E2_invOutP tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage4 (ZMod M96)).n = 4 := rfl
  simp only [hn0]
  rw [invInner_invOutP_cast hM96 _ _ _ _ (c % 4) hmod]
  congr 1
  unfold stage2
  interval_cases (c / 4) <;> (refine Prod.ext ?_ (Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_)) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7]
private def P1 : List ℕ := [0,2,4,6]
private def N1 : List ℕ := [1,3,5,7]
private def P2 : List ℕ := [0,4]
private def N2 : List ℕ := [2,6]
private def P3 : List ℕ := [1,5]
private def N3 : List ℕ := [3,7]
private def P4 : List ℕ := [0,1,2,3]
private def N4 : List ℕ := [4,5,6,7]
private def P5 : List ℕ := [0,2,5,7]
private def N5 : List ℕ := [1,3,4,6]
private def P6 : List ℕ := [0,6]
private def N6 : List ℕ := [2,4]
private def P7 : List ℕ := [1,7]
private def N7 : List ℕ := [3,5]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1 = ∑ c ∈ range 8, (sgn 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 8, (sgn 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.2.2.re = ∑ c ∈ range 8, (sgn 2 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.2.2.im = ∑ c ∈ range 8, (sgn 3 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).2.1 = ∑ c ∈ range 8, (sgn 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 8, (sgn 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).2.2.2.re = ∑ c ∈ range 8, (sgn 2 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).2.2.2.im = ∑ c ∈ range 8, (sgn 3 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P7, N7, List.sum_cons]; ring
end Fwd

private abbrev oS_D : ℕ := oS_D18

private def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
private noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S1 : { r : ℕ × ℕ // r = runPS1_18 initB0 } := by refine ⟨?v, haveI _x : ?v = runPS1_18 initB0 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S2 : { r : ℕ × PhaseWin18 // r = runPS2_18 initB0 } := by refine ⟨?v, haveI _x : ?v = runPS2_18 initB0 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S3 : { r : ℕ × PhaseWin18 // r = runPS3_18 initB0 b0S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS3_18 initB0 b0S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S4 : { r : ℕ × PhaseWin18 // r = runPS4_18 b0S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS4_18 b0S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S5 : { r : PhaseWin18 // r = runPS5_18 b0S2.1.1 b0S3.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS5_18 b0S2.1.1 b0S3.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S67 : { r : PhaseWin18 × PhaseWin18 // r = runPS67_18 b0S3.1.1 b0S4.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS67_18 b0S3.1.1 b0S4.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b0Lo0.1) b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b0Lo0.1) b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b0Hi0.1) b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b0Hi0.1) b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo2 : { x : ℕ // x = stepLo18 1 b0Lo1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b0Lo1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi2 : { x : ℕ // x = stepHi18 1 b0Hi1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b0Hi1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo3 : { x : ℕ // x = stepLo18 2 b0Lo2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b0Lo2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi3 : { x : ℕ // x = stepHi18 2 b0Hi2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b0Hi2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB1Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P1) (sumL r N1)
private noncomputable def initB1 : ℕ := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S1 : { r : ℕ × ℕ // r = runPS1_18 initB1 } := by refine ⟨?v, haveI _x : ?v = runPS1_18 initB1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S2 : { r : ℕ × PhaseWin18 // r = runPS2_18 initB1 } := by refine ⟨?v, haveI _x : ?v = runPS2_18 initB1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S3 : { r : ℕ × PhaseWin18 // r = runPS3_18 initB1 b1S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS3_18 initB1 b1S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S4 : { r : ℕ × PhaseWin18 // r = runPS4_18 b1S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS4_18 b1S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S5 : { r : PhaseWin18 // r = runPS5_18 b1S2.1.1 b1S3.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS5_18 b1S2.1.1 b1S3.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S67 : { r : PhaseWin18 × PhaseWin18 // r = runPS67_18 b1S3.1.1 b1S4.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS67_18 b1S3.1.1 b1S4.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b1Lo0.1) b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b1Lo0.1) b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b1Hi0.1) b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b1Hi0.1) b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo2 : { x : ℕ // x = stepLo18 1 b1Lo1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b1Lo1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi2 : { x : ℕ // x = stepHi18 1 b1Hi1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b1Hi1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo3 : { x : ℕ // x = stepLo18 2 b1Lo2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b1Lo2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi3 : { x : ℕ // x = stepHi18 2 b1Hi2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b1Hi2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB2Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P2) (sumL r N2), sb (24 * len 2) (sumL r P3) (sumL r N3))
private noncomputable def initB2 : (ℕ × ℕ) := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2S1 : { r : (ℕ × ℕ) × (ℕ × ℕ) // r = runPQ1_18 initB2 } := by refine ⟨?v, haveI _x : ?v = runPQ1_18 initB2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2S2 : { r : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) // r = runPQ2_18 initB2 } := by refine ⟨?v, haveI _x : ?v = runPQ2_18 initB2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2S3 : { r : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) // r = runPQ3_18 initB2 b2S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ3_18 initB2 b2S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2S4 : { r : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) // r = runPQ4_18 b2S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ4_18 b2S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2S5 : { r : PhaseWin18 × PhaseWin18 // r = runPQ5_18 b2S2.1.1 b2S3.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ5_18 b2S2.1.1 b2S3.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2S67 : { r : (PhaseWin18 × PhaseWin18) × (PhaseWin18 × PhaseWin18) // r = runPQ67_18 b2S3.1.1 b2S4.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ67_18 b2S3.1.1 b2S4.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b2S1.1.1 b2S2.1.2.1 b2S3.1.2.1 b2S4.1.2.1 b2S5.1.1 b2S67.1.1.1 b2S67.1.2.1) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b2S1.1.1 b2S2.1.2.1 b2S3.1.2.1 b2S4.1.2.1 b2S5.1.1 b2S67.1.1.1 b2S67.1.2.1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b2S1.1.1 b2S2.1.2.1 b2S3.1.2.1 b2S4.1.2.1 b2S5.1.1 b2S67.1.1.1 b2S67.1.2.1) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b2S1.1.1 b2S2.1.2.1 b2S3.1.2.1 b2S4.1.2.1 b2S5.1.1 b2S67.1.1.1 b2S67.1.2.1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b2c0Lo0.1) b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b2c0Lo0.1) b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b2c0Hi0.1) b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b2c0Hi0.1) b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Lo2 : { x : ℕ // x = stepLo18 1 b2c0Lo1.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b2c0Lo1.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Hi2 : { x : ℕ // x = stepHi18 1 b2c0Hi1.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b2c0Hi1.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Lo3 : { x : ℕ // x = stepLo18 2 b2c0Lo2.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b2c0Lo2.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c0Hi3 : { x : ℕ // x = stepHi18 2 b2c0Hi2.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b2c0Hi2.1 b2S2.1.2.1.wBase b2S3.1.2.1.wBase b2S4.1.2.1.wBase b2S5.1.1.wBase b2S67.1.1.1.wBase b2S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b2S1.1.2 b2S2.1.2.2 b2S3.1.2.2 b2S4.1.2.2 b2S5.1.2 b2S67.1.1.2 b2S67.1.2.2) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b2S1.1.2 b2S2.1.2.2 b2S3.1.2.2 b2S4.1.2.2 b2S5.1.2 b2S67.1.1.2 b2S67.1.2.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b2S1.1.2 b2S2.1.2.2 b2S3.1.2.2 b2S4.1.2.2 b2S5.1.2 b2S67.1.1.2 b2S67.1.2.2) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b2S1.1.2 b2S2.1.2.2 b2S3.1.2.2 b2S4.1.2.2 b2S5.1.2 b2S67.1.1.2 b2S67.1.2.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b2c1Lo0.1) b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b2c1Lo0.1) b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b2c1Hi0.1) b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b2c1Hi0.1) b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Lo2 : { x : ℕ // x = stepLo18 1 b2c1Lo1.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b2c1Lo1.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Hi2 : { x : ℕ // x = stepHi18 1 b2c1Hi1.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b2c1Hi1.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Lo3 : { x : ℕ // x = stepLo18 2 b2c1Lo2.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b2c1Lo2.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2c1Hi3 : { x : ℕ // x = stepHi18 2 b2c1Hi2.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b2c1Hi2.1 b2S2.1.2.2.wBase b2S3.1.2.2.wBase b2S4.1.2.2.wBase b2S5.1.2.wBase b2S67.1.1.2.wBase b2S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB3Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P4) (sumL r N4)
private noncomputable def initB3 : ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S1 : { r : ℕ × ℕ // r = runPS1_18 initB3 } := by refine ⟨?v, haveI _x : ?v = runPS1_18 initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S2 : { r : ℕ × PhaseWin18 // r = runPS2_18 initB3 } := by refine ⟨?v, haveI _x : ?v = runPS2_18 initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S3 : { r : ℕ × PhaseWin18 // r = runPS3_18 initB3 b3S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS3_18 initB3 b3S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S4 : { r : ℕ × PhaseWin18 // r = runPS4_18 b3S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS4_18 b3S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S5 : { r : PhaseWin18 // r = runPS5_18 b3S2.1.1 b3S3.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS5_18 b3S2.1.1 b3S3.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S67 : { r : PhaseWin18 × PhaseWin18 // r = runPS67_18 b3S3.1.1 b3S4.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS67_18 b3S3.1.1 b3S4.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b3S1.1 b3S2.1.2 b3S3.1.2 b3S4.1.2 b3S5.1 b3S67.1.1 b3S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b3S1.1 b3S2.1.2 b3S3.1.2 b3S4.1.2 b3S5.1 b3S67.1.1 b3S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b3S1.1 b3S2.1.2 b3S3.1.2 b3S4.1.2 b3S5.1 b3S67.1.1 b3S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b3S1.1 b3S2.1.2 b3S3.1.2 b3S4.1.2 b3S5.1 b3S67.1.1 b3S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b3Lo0.1) b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b3Lo0.1) b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b3Hi0.1) b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b3Hi0.1) b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Lo2 : { x : ℕ // x = stepLo18 1 b3Lo1.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b3Lo1.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Hi2 : { x : ℕ // x = stepHi18 1 b3Hi1.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b3Hi1.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Lo3 : { x : ℕ // x = stepLo18 2 b3Lo2.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b3Lo2.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3Hi3 : { x : ℕ // x = stepHi18 2 b3Hi2.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b3Hi2.1 b3S2.1.2.wBase b3S3.1.2.wBase b3S4.1.2.wBase b3S5.1.wBase b3S67.1.1.wBase b3S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P5) (sumL r N5)
private noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4S1 : { r : ℕ × ℕ // r = runPS1_18 initB4 } := by refine ⟨?v, haveI _x : ?v = runPS1_18 initB4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4S2 : { r : ℕ × PhaseWin18 // r = runPS2_18 initB4 } := by refine ⟨?v, haveI _x : ?v = runPS2_18 initB4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4S3 : { r : ℕ × PhaseWin18 // r = runPS3_18 initB4 b4S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS3_18 initB4 b4S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4S4 : { r : ℕ × PhaseWin18 // r = runPS4_18 b4S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS4_18 b4S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4S5 : { r : PhaseWin18 // r = runPS5_18 b4S2.1.1 b4S3.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS5_18 b4S2.1.1 b4S3.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4S67 : { r : PhaseWin18 × PhaseWin18 // r = runPS67_18 b4S3.1.1 b4S4.1.1 } := by refine ⟨?v, haveI _x : ?v = runPS67_18 b4S3.1.1 b4S4.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b4S1.1 b4S2.1.2 b4S3.1.2 b4S4.1.2 b4S5.1 b4S67.1.1 b4S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b4S1.1 b4S2.1.2 b4S3.1.2 b4S4.1.2 b4S5.1 b4S67.1.1 b4S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b4S1.1 b4S2.1.2 b4S3.1.2 b4S4.1.2 b4S5.1 b4S67.1.1 b4S67.1.2) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b4S1.1 b4S2.1.2 b4S3.1.2 b4S4.1.2 b4S5.1 b4S67.1.1 b4S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b4Lo0.1) b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b4Lo0.1) b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b4Hi0.1) b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b4Hi0.1) b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Lo2 : { x : ℕ // x = stepLo18 1 b4Lo1.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b4Lo1.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Hi2 : { x : ℕ // x = stepHi18 1 b4Hi1.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b4Hi1.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Lo3 : { x : ℕ // x = stepLo18 2 b4Lo2.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b4Lo2.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b4Hi3 : { x : ℕ // x = stepHi18 2 b4Hi2.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b4Hi2.1 b4S2.1.2.wBase b4S3.1.2.wBase b4S4.1.2.wBase b4S5.1.wBase b4S67.1.1.wBase b4S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7))
private noncomputable def initB5 : (ℕ × ℕ) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S1 : { r : (ℕ × ℕ) × (ℕ × ℕ) // r = runPQ1_18 initB5 } := by refine ⟨?v, haveI _x : ?v = runPQ1_18 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S2 : { r : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) // r = runPQ2_18 initB5 } := by refine ⟨?v, haveI _x : ?v = runPQ2_18 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S3 : { r : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) // r = runPQ3_18 initB5 b5S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ3_18 initB5 b5S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S4 : { r : (ℕ × ℕ) × (PhaseWin18 × PhaseWin18) // r = runPQ4_18 b5S2.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ4_18 b5S2.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S5 : { r : PhaseWin18 × PhaseWin18 // r = runPQ5_18 b5S2.1.1 b5S3.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ5_18 b5S2.1.1 b5S3.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S67 : { r : (PhaseWin18 × PhaseWin18) × (PhaseWin18 × PhaseWin18) // r = runPQ67_18 b5S3.1.1 b5S4.1.1 } := by refine ⟨?v, haveI _x : ?v = runPQ67_18 b5S3.1.1 b5S4.1.1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b5S1.1.1 b5S2.1.2.1 b5S3.1.2.1 b5S4.1.2.1 b5S5.1.1 b5S67.1.1.1 b5S67.1.2.1) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b5S1.1.1 b5S2.1.2.1 b5S3.1.2.1 b5S4.1.2.1 b5S5.1.1 b5S67.1.1.1 b5S67.1.2.1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b5S1.1.1 b5S2.1.2.1 b5S3.1.2.1 b5S4.1.2.1 b5S5.1.1 b5S67.1.1.1 b5S67.1.2.1) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b5S1.1.1 b5S2.1.2.1 b5S3.1.2.1 b5S4.1.2.1 b5S5.1.1 b5S67.1.1.1 b5S67.1.2.1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b5c0Lo0.1) b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b5c0Lo0.1) b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b5c0Hi0.1) b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b5c0Hi0.1) b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Lo2 : { x : ℕ // x = stepLo18 1 b5c0Lo1.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b5c0Lo1.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Hi2 : { x : ℕ // x = stepHi18 1 b5c0Hi1.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b5c0Hi1.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Lo3 : { x : ℕ // x = stepLo18 2 b5c0Lo2.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b5c0Lo2.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c0Hi3 : { x : ℕ // x = stepHi18 2 b5c0Hi2.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b5c0Hi2.1 b5S2.1.2.1.wBase b5S3.1.2.1.wBase b5S4.1.2.1.wBase b5S5.1.1.wBase b5S67.1.1.1.wBase b5S67.1.2.1.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Lo0 : { x : ℕ // x = finLo (mkPhaseLW0 b5S1.1.2 b5S2.1.2.2 b5S3.1.2.2 b5S4.1.2.2 b5S5.1.2 b5S67.1.1.2 b5S67.1.2.2) } := by refine ⟨?v, haveI _x : ?v = finLo (mkPhaseLW0 b5S1.1.2 b5S2.1.2.2 b5S3.1.2.2 b5S4.1.2.2 b5S5.1.2 b5S67.1.1.2 b5S67.1.2.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Hi0 : { x : ℕ // x = finHi (mkPhaseLW0 b5S1.1.2 b5S2.1.2.2 b5S3.1.2.2 b5S4.1.2.2 b5S5.1.2 b5S67.1.1.2 b5S67.1.2.2) } := by refine ⟨?v, haveI _x : ?v = finHi (mkPhaseLW0 b5S1.1.2 b5S2.1.2.2 b5S3.1.2.2 b5S4.1.2.2 b5S5.1.2 b5S67.1.1.2 b5S67.1.2.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Lo1 : { x : ℕ // x = stepLo18 0 (md (96 * ndS) b5c1Lo0.1) b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 0 (md (96 * ndS) b5c1Lo0.1) b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Hi1 : { x : ℕ // x = stepHi18 0 (md (96 * ndS) b5c1Hi0.1) b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 0 (md (96 * ndS) b5c1Hi0.1) b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Lo2 : { x : ℕ // x = stepLo18 1 b5c1Lo1.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 1 b5c1Lo1.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Hi2 : { x : ℕ // x = stepHi18 1 b5c1Hi1.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 1 b5c1Hi1.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Lo3 : { x : ℕ // x = stepLo18 2 b5c1Lo2.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo18 2 b5c1Lo2.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5c1Hi3 : { x : ℕ // x = stepHi18 2 b5c1Hi2.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi18 2 b5c1Hi2.1 b5S2.1.2.2.wBase b5S3.1.2.2.wBase b5S4.1.2.2.wBase b5S5.1.2.wBase b5S67.1.1.2.wBase b5S67.1.2.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
noncomputable def fullLo_0 : ℕ := b0Lo0.1
noncomputable def fullHi_0 : ℕ := b0Hi0.1
noncomputable def fullLo_1 : ℕ := b1Lo0.1
noncomputable def fullHi_1 : ℕ := b1Hi0.1
noncomputable def fullLo_2 : ℕ := b2c0Lo0.1
noncomputable def fullHi_2 : ℕ := b2c0Hi0.1
noncomputable def fullLo_3 : ℕ := b2c1Lo0.1
noncomputable def fullHi_3 : ℕ := b2c1Hi0.1
noncomputable def fullLo_4 : ℕ := b3Lo0.1
noncomputable def fullHi_4 : ℕ := b3Hi0.1
noncomputable def fullLo_5 : ℕ := b4Lo0.1
noncomputable def fullHi_5 : ℕ := b4Hi0.1
noncomputable def fullLo_6 : ℕ := b5c0Lo0.1
noncomputable def fullHi_6 : ℕ := b5c0Hi0.1
noncomputable def fullLo_7 : ℕ := b5c1Lo0.1
noncomputable def fullHi_7 : ℕ := b5c1Hi0.1
noncomputable def phaseLo_0_0 : ℕ := (md (96 * ndS) b0Lo0.1)
noncomputable def phaseHi_0_0 : ℕ := (md (96 * ndS) b0Hi0.1)
noncomputable def phaseLo_0_1 : ℕ := b0Lo1.1
noncomputable def phaseHi_0_1 : ℕ := b0Hi1.1
noncomputable def phaseLo_0_2 : ℕ := b0Lo2.1
noncomputable def phaseHi_0_2 : ℕ := b0Hi2.1
noncomputable def phaseLo_0_3 : ℕ := b0Lo3.1
noncomputable def phaseHi_0_3 : ℕ := b0Hi3.1
noncomputable def phaseLo_1_0 : ℕ := (md (96 * ndS) b1Lo0.1)
noncomputable def phaseHi_1_0 : ℕ := (md (96 * ndS) b1Hi0.1)
noncomputable def phaseLo_1_1 : ℕ := b1Lo1.1
noncomputable def phaseHi_1_1 : ℕ := b1Hi1.1
noncomputable def phaseLo_1_2 : ℕ := b1Lo2.1
noncomputable def phaseHi_1_2 : ℕ := b1Hi2.1
noncomputable def phaseLo_1_3 : ℕ := b1Lo3.1
noncomputable def phaseHi_1_3 : ℕ := b1Hi3.1
noncomputable def phaseLo_4_0 : ℕ := (md (96 * ndS) b3Lo0.1)
noncomputable def phaseHi_4_0 : ℕ := (md (96 * ndS) b3Hi0.1)
noncomputable def phaseLo_4_1 : ℕ := b3Lo1.1
noncomputable def phaseHi_4_1 : ℕ := b3Hi1.1
noncomputable def phaseLo_4_2 : ℕ := b3Lo2.1
noncomputable def phaseHi_4_2 : ℕ := b3Hi2.1
noncomputable def phaseLo_4_3 : ℕ := b3Lo3.1
noncomputable def phaseHi_4_3 : ℕ := b3Hi3.1
noncomputable def phaseLo_5_0 : ℕ := (md (96 * ndS) b4Lo0.1)
noncomputable def phaseHi_5_0 : ℕ := (md (96 * ndS) b4Hi0.1)
noncomputable def phaseLo_5_1 : ℕ := b4Lo1.1
noncomputable def phaseHi_5_1 : ℕ := b4Hi1.1
noncomputable def phaseLo_5_2 : ℕ := b4Lo2.1
noncomputable def phaseHi_5_2 : ℕ := b4Hi2.1
noncomputable def phaseLo_5_3 : ℕ := b4Lo3.1
noncomputable def phaseHi_5_3 : ℕ := b4Hi3.1

private def checkPFull (bias86 loTab hiTab : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 8 0 fun c =>
    allLe ndS loTab (md (96 * ndS) (Nat.add (invOutP pLo c) bias86)) &&
    allLe ndS (md (96 * ndS) (Nat.add (invOutP pHi c) bias86)) hiTab

private def checkPTrunc (bias86 loTab hiTab : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 8 0 fun c =>
    allLe (ndS - 1) loTab (md (96 * (ndS - 1)) (md (96 * ndS) (Nat.add (invOutP pLo c) bias86))) &&
    allLe (ndS - 1) (md (96 * (ndS - 1)) (md (96 * ndS) (Nat.add (invOutP pHi c) bias86))) hiTab

private def checkPWrap (bias86 loTab hiTab : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 8 0 fun c =>
    allLe (ndS - 1) loTab (md (96 * (ndS - 1)) (md (96 * ndS) (Nat.add (invOutP pLo c) bias86))) &&
    allLe (ndS - 1) ((md (96 * ndS) (Nat.add (invOutP pHi c) bias86)) >>> 96) hiTab

private noncomputable def verifyP0 : Bool :=
  bindZ (S1_buildLinTabPhase 0 loLineW_q16 lastLo0_q16 lastLo1_q16) fun loTab0 =>
  bindZ (S1_buildLinTabPhase 0 hiLineW_q16 lastHi0_q16 lastHi1_q16) fun hiTab0 =>
  checkPFull (oS_D * 2 ^ 86) loTab0 hiTab0 ⟨(md (96 * ndS) b0Lo0.1), (md (96 * ndS) b1Lo0.1), (md (96 * ndS) b2c0Lo0.1), (md (96 * ndS) b2c1Lo0.1), (md (96 * ndS) b3Lo0.1), (md (96 * ndS) b4Lo0.1), (md (96 * ndS) b5c0Lo0.1), (md (96 * ndS) b5c1Lo0.1)⟩ ⟨b0Hi1.1, b1Hi1.1, b2c0Hi1.1, b2c1Hi1.1, b3Hi1.1, b4Hi1.1, b5c0Hi1.1, b5c1Hi1.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP0_ok : verifyP0 = true := by decide +kernel

private noncomputable def verifyP1 : Bool :=
  bindZ (S1_buildLinTabPhase 1 loLineW_q16 lastLo0_q16 lastLo1_q16) fun loTab1 =>
  bindZ (S1_buildLinTabPhase 1 hiLineW_q16 lastHi0_q16 lastHi1_q16) fun hiTab1 =>
  checkPFull (oS_D * 2 ^ 86) loTab1 hiTab1 ⟨b0Lo1.1, b1Lo1.1, b2c0Lo1.1, b2c1Lo1.1, b3Lo1.1, b4Lo1.1, b5c0Lo1.1, b5c1Lo1.1⟩ ⟨b0Hi2.1, b1Hi2.1, b2c0Hi2.1, b2c1Hi2.1, b3Hi2.1, b4Hi2.1, b5c0Hi2.1, b5c1Hi2.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP1_ok : verifyP1 = true := by decide +kernel

private noncomputable def verifyP2 : Bool :=
  bindZ (S1_buildLinTabPhase 2 loLineW_q16 lastLo0_q16 lastLo1_q16) fun loTab2 =>
  bindZ (S1_buildLinTabPhase 2 hiLineW_q16 lastHi0_q16 lastHi1_q16) fun hiTab2 =>
  checkPTrunc (oS_D * 2 ^ 86) loTab2 hiTab2 ⟨b0Lo2.1, b1Lo2.1, b2c0Lo2.1, b2c1Lo2.1, b3Lo2.1, b4Lo2.1, b5c0Lo2.1, b5c1Lo2.1⟩ ⟨b0Hi3.1, b1Hi3.1, b2c0Hi3.1, b2c1Hi3.1, b3Hi3.1, b4Hi3.1, b5c0Hi3.1, b5c1Hi3.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP2_ok : verifyP2 = true := by decide +kernel

private noncomputable def verifyP3 : Bool :=
  bindZ (S1_buildLinTabPhase 3 loLineW_q16 lastLo0_q16 lastLo1_q16) fun loTab3 =>
  bindZ (S1_buildLinTabPhase 3 hiLineW_q16 lastHi0_q16 lastHi1_q16) fun hiTab3 =>
  checkPWrap (oS_D * 2 ^ 86) loTab3 hiTab3 ⟨b0Lo3.1, b1Lo3.1, b2c0Lo3.1, b2c1Lo3.1, b3Lo3.1, b4Lo3.1, b5c0Lo3.1, b5c1Lo3.1⟩ ⟨(md (96 * ndS) b0Hi0.1), (md (96 * ndS) b1Hi0.1), (md (96 * ndS) b2c0Hi0.1), (md (96 * ndS) b2c1Hi0.1), (md (96 * ndS) b3Hi0.1), (md (96 * ndS) b4Hi0.1), (md (96 * ndS) b5c0Hi0.1), (md (96 * ndS) b5c1Hi0.1)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP3_ok : verifyP3 = true := by decide +kernel

def G : GroupSpec 16 :=
  mkGroupSpec 8 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem dl_spec_all : ∀ r < 16, r.Coprime 16 → dl r < 8 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 : ℕ) (h0 : a0 < 4 := by decide) (h1 : a1 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 c| ≤ 1 := fun c hc => sgn_abs a0 a1 c h0 h1 hc

private theorem rowExp_eq (c : ℕ) (hc : c < 8) :
    rowExp c = packed 24 n1 (fun i => count 16 B0 logBin 1 (res c) (origin + i)) := by
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  interval_cases c
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_0.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 1 (origin + j)) from er32_packed 0 (by decide), show er32_4.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 17 (origin + j)) from er32_packed 4 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 1) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [1, 17] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 1 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_1.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 5 (origin + j)) from er32_packed 1 (by decide), show er32_5.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 21 (origin + j)) from er32_packed 5 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 5) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [5, 21] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 5 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_2.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 25 (origin + j)) from er32_packed 2 (by decide), show er32_6.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 9 (origin + j)) from er32_packed 6 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 9) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [25, 9] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 9 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_3.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 29 (origin + j)) from er32_packed 3 (by decide), show er32_7.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 13 (origin + j)) from er32_packed 7 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 13) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [29, 13] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 13 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_8.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 31 (origin + j)) from er32_packed 8 (by decide), show er32_12.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 15 (origin + j)) from er32_packed 12 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 15) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [31, 15] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 15 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_9.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 27 (origin + j)) from er32_packed 9 (by decide), show er32_13.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 11 (origin + j)) from er32_packed 13 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 11) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [27, 11] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 11 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_10.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 7 (origin + j)) from er32_packed 10 (by decide), show er32_14.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 23 (origin + j)) from er32_packed 14 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 7) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [7, 23] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 7 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · dsimp only [rowExp, res, resList, List.getD]
    rw [show er32_11.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 3 (origin + j)) from er32_packed 11 (by decide), show er32_15.1 = packed 24 n1 (fun j => count 32 B0 logBin 1 19 (origin + j)) from er32_packed 15 (by decide)]
    simp only [hadd]; rw [pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 16) (M := 32) (B := B0) (k := 1) (a := 3) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [3, 19] (by decide) (by decide) (by decide)
    change _ = count 16 B0 logBin 1 3 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 8) :
    rowExp c = (tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) := by
  let bin0 : ℕ → ℕ := fun m => logBin m - origin
  have hdeg : (tp G B0 bin0 1 c).natDegree < n1 := by
    by_cases h0 : tp G B0 bin0 1 c = 0
    · rw [h0, Polynomial.natDegree_zero]; dsimp only [n1]; omega
    · apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro i hi
      rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]
      exact count_zero_of_gt logBin atom_le_topBin (by dsimp only [n1, origin, topBin] at hi ⊢; omega)
  have hev : (tp G B0 bin0 1 c).eval (2 ^ 24) = packed 24 n1 (tp G B0 bin0 1 c).coeff :=
    Polynomial.eval_eq_sum_range' hdeg (2 ^ 24)
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 16 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 8, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk

abbrev pPair (M96 r : ℕ) (sgnF : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  pPair18 G M96 r sgnF lo hi

private theorem oS_D_eq : oS_D = ones 96 ndS := oS_D18_eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block0_sound {Mn : ℕ} (hMn : Mn = 2 ^ (96 * nodes)) {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) :
    tPair G Mn (sgn 0 0) b0Lo0.1 b0Hi0.1 ∧ pPair M96 0 (sgn 0 0) (md (96 * ndS) b0Lo0.1) (md (96 * ndS) b0Hi0.1) ∧ pPair M96 1 (sgn 0 0) b0Lo1.1 b0Hi1.1 ∧ pPair M96 2 (sgn 0 0) b0Lo2.1 b0Hi2.1 ∧ pPair M96 3 (sgn 0 0) b0Lo3.1 b0Hi3.1 := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB0 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.1 := fun M _hM => by
    dsimp only [initB0, initB0Fn]; exact sumL_eq (hre_M M) (sgn 0 0) P0 _ (fl0 _)
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((initB0 : ℕ) : ZMod M) ^ k = ∑ c ∈ range 8, (sgn 0 0 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).1.1) (tf_k M k hk1)
    simp only [prod_fst_pow] at htf
    rw [← htf]; exact fl0 _
  exact blk_phase_sound_S18 G hMn hM96 (sgn 0 0) (SA 0 0) initB0 b0S1.1 b0S2.1 b0S3.1 b0S4.1 b0S5.1 b0S67.1 b0Lo0.1 b0Hi0.1 b0Lo1.1 b0Hi1.1 b0Lo2.1 b0Hi2.1 b0Lo3.1 b0Hi3.1 b0S1.2 b0S2.2 b0S3.2 b0S4.2 b0S5.2 b0S67.2 b0Lo0.2 b0Hi0.2 b0Lo1.2 b0Hi1.2 b0Lo2.2 b0Hi2.2 b0Lo3.2 b0Hi3.2 hpow
theorem tpair_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 0 0) fullLo_0 fullHi_0 := (block0_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).1
theorem ppair_0_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 0 0) phaseLo_0_0 phaseHi_0_0 := (block0_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.1
theorem ppair_0_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 0 0) phaseLo_0_1 phaseHi_0_1 := (block0_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.1
theorem ppair_0_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 0 0) phaseLo_0_2 phaseHi_0_2 := (block0_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.1
theorem ppair_0_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 0 0) phaseLo_0_3 phaseHi_0_3 := (block0_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block1_sound {Mn : ℕ} (hMn : Mn = 2 ^ (96 * nodes)) {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) :
    tPair G Mn (sgn 1 0) b1Lo0.1 b1Hi0.1 ∧ pPair M96 0 (sgn 1 0) (md (96 * ndS) b1Lo0.1) (md (96 * ndS) b1Hi0.1) ∧ pPair M96 1 (sgn 1 0) b1Lo1.1 b1Hi1.1 ∧ pPair M96 2 (sgn 1 0) b1Lo2.1 b1Hi2.1 ∧ pPair M96 3 (sgn 1 0) b1Lo3.1 b1Hi3.1 := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB1 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := fun M hM => by
    dsimp only [initB1, initB1Fn]; exact sb_sumL_eq hM (hre_M M) (sgn 1 0) P1 N1 _ (fl1 _)
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((initB1 : ℕ) : ZMod M) ^ k = ∑ c ∈ range 8, (sgn 1 0 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [← htf]; exact fl1 _
  exact blk_phase_sound_S18 G hMn hM96 (sgn 1 0) (SA 1 0) initB1 b1S1.1 b1S2.1 b1S3.1 b1S4.1 b1S5.1 b1S67.1 b1Lo0.1 b1Hi0.1 b1Lo1.1 b1Hi1.1 b1Lo2.1 b1Hi2.1 b1Lo3.1 b1Hi3.1 b1S1.2 b1S2.2 b1S3.2 b1S4.2 b1S5.2 b1S67.2 b1Lo0.2 b1Hi0.2 b1Lo1.2 b1Hi1.2 b1Lo2.2 b1Hi2.2 b1Lo3.2 b1Hi3.2 hpow
theorem tpair_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 1 0) fullLo_1 fullHi_1 := (block1_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).1
theorem ppair_1_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 1 0) phaseLo_1_0 phaseHi_1_0 := (block1_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.1
theorem ppair_1_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 1 0) phaseLo_1_1 phaseHi_1_1 := (block1_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.1
theorem ppair_1_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 1 0) phaseLo_1_2 phaseHi_1_2 := (block1_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.1
theorem ppair_1_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 1 0) phaseLo_1_3 phaseHi_1_3 := (block1_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {Mn : ℕ} (hMn : Mn = 2 ^ (96 * nodes)) {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) :
    (tPair G Mn (sgn 2 0) b2c0Lo0.1 b2c0Hi0.1 ∧ pPair M96 0 (sgn 2 0) (md (96 * ndS) b2c0Lo0.1) (md (96 * ndS) b2c0Hi0.1) ∧ pPair M96 1 (sgn 2 0) b2c0Lo1.1 b2c0Hi1.1 ∧ pPair M96 2 (sgn 2 0) b2c0Lo2.1 b2c0Hi2.1 ∧ pPair M96 3 (sgn 2 0) b2c0Lo3.1 b2c0Hi3.1) ∧ (tPair G Mn (sgn 3 0) b2c1Lo0.1 b2c1Hi0.1 ∧ pPair M96 0 (sgn 3 0) (md (96 * ndS) b2c1Lo0.1) (md (96 * ndS) b2c1Hi0.1) ∧ pPair M96 1 (sgn 3 0) b2c1Lo1.1 b2c1Hi1.1 ∧ pPair M96 2 (sgn 3 0) b2c1Lo2.1 b2c1Hi2.1 ∧ pPair M96 3 (sgn 3 0) b2c1Lo3.1 b2c1Hi3.1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB2 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2 := fun M hM => by
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 2 0) P2 N2 _ (fl2 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 3 0) P3 N3 _ (fl3 _)
    exact QuadraticAlgebra.ext c0 c1
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → (castI (fun x : ℕ => (x : ZMod M)) initB2 ^ k).re = ∑ c ∈ range 8, (sgn 2 0 c : ZMod M) * RK M k c ∧ (castI (fun x : ℕ => (x : ZMod M)) initB2 ^ k).im = ∑ c ∈ range 8, (sgn 3 0 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [← htf]; exact ⟨fl2 _, fl3 _⟩
  exact blk_phase_sound_Qi18 G hMn hM96 (sgn 2 0) (sgn 3 0) (SA 2 0) (SA 3 0) initB2 b2S1.1 b2S2.1 b2S3.1 b2S4.1 b2S5.1 b2S67.1 b2c0Lo0.1 b2c0Hi0.1 b2c0Lo1.1 b2c0Hi1.1 b2c0Lo2.1 b2c0Hi2.1 b2c0Lo3.1 b2c0Hi3.1 b2c1Lo0.1 b2c1Hi0.1 b2c1Lo1.1 b2c1Hi1.1 b2c1Lo2.1 b2c1Hi2.1 b2c1Lo3.1 b2c1Hi3.1 b2S1.2 b2S2.2 b2S3.2 b2S4.2 b2S5.2 b2S67.2 b2c0Lo0.2 b2c0Hi0.2 b2c0Lo1.2 b2c0Hi1.2 b2c0Lo2.2 b2c0Hi2.2 b2c0Lo3.2 b2c0Hi3.2 b2c1Lo0.2 b2c1Hi0.2 b2c1Lo1.2 b2c1Hi1.2 b2c1Lo2.2 b2c1Hi2.2 b2c1Lo3.2 b2c1Hi3.2 hpow
theorem tpair_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 2 0) fullLo_2 fullHi_2 := (block2_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).1.1
private theorem ppair_2_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 2 0) (md (96 * ndS) b2c0Lo0.1) (md (96 * ndS) b2c0Hi0.1) := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.1
private theorem ppair_2_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 2 0) b2c0Lo1.1 b2c0Hi1.1 := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.2.1
private theorem ppair_2_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 2 0) b2c0Lo2.1 b2c0Hi2.1 := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.2.2.1
private theorem ppair_2_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 2 0) b2c0Lo3.1 b2c0Hi3.1 := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.2.2.2
theorem tpair_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 3 0) fullLo_3 fullHi_3 := (block2_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).2.1
private theorem ppair_3_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 3 0) (md (96 * ndS) b2c1Lo0.1) (md (96 * ndS) b2c1Hi0.1) := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.1
private theorem ppair_3_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 3 0) b2c1Lo1.1 b2c1Hi1.1 := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.1
private theorem ppair_3_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 3 0) b2c1Lo2.1 b2c1Hi2.1 := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2.1
private theorem ppair_3_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 3 0) b2c1Lo3.1 b2c1Hi3.1 := (block2_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {Mn : ℕ} (hMn : Mn = 2 ^ (96 * nodes)) {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) :
    tPair G Mn (sgn 0 1) b3Lo0.1 b3Hi0.1 ∧ pPair M96 0 (sgn 0 1) (md (96 * ndS) b3Lo0.1) (md (96 * ndS) b3Hi0.1) ∧ pPair M96 1 (sgn 0 1) b3Lo1.1 b3Hi1.1 ∧ pPair M96 2 (sgn 0 1) b3Lo2.1 b3Hi2.1 ∧ pPair M96 3 (sgn 0 1) b3Lo3.1 b3Hi3.1 := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB3 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1 := fun M hM => by
    dsimp only [initB3, initB3Fn]; exact sb_sumL_eq hM (hre_M M) (sgn 0 1) P4 N4 _ (fl4 _)
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((initB3 : ℕ) : ZMod M) ^ k = ∑ c ∈ range 8, (sgn 0 1 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [← htf]; exact fl4 _
  exact blk_phase_sound_S18 G hMn hM96 (sgn 0 1) (SA 0 1) initB3 b3S1.1 b3S2.1 b3S3.1 b3S4.1 b3S5.1 b3S67.1 b3Lo0.1 b3Hi0.1 b3Lo1.1 b3Hi1.1 b3Lo2.1 b3Hi2.1 b3Lo3.1 b3Hi3.1 b3S1.2 b3S2.2 b3S3.2 b3S4.2 b3S5.2 b3S67.2 b3Lo0.2 b3Hi0.2 b3Lo1.2 b3Hi1.2 b3Lo2.2 b3Hi2.2 b3Lo3.2 b3Hi3.2 hpow
theorem tpair_4 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 0 1) fullLo_4 fullHi_4 := (block3_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).1
theorem ppair_4_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 0 1) phaseLo_4_0 phaseHi_4_0 := (block3_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.1
theorem ppair_4_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 0 1) phaseLo_4_1 phaseHi_4_1 := (block3_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.1
theorem ppair_4_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 0 1) phaseLo_4_2 phaseHi_4_2 := (block3_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.1
theorem ppair_4_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 0 1) phaseLo_4_3 phaseHi_4_3 := (block3_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {Mn : ℕ} (hMn : Mn = 2 ^ (96 * nodes)) {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) :
    tPair G Mn (sgn 1 1) b4Lo0.1 b4Hi0.1 ∧ pPair M96 0 (sgn 1 1) (md (96 * ndS) b4Lo0.1) (md (96 * ndS) b4Hi0.1) ∧ pPair M96 1 (sgn 1 1) b4Lo1.1 b4Hi1.1 ∧ pPair M96 2 (sgn 1 1) b4Lo2.1 b4Hi2.1 ∧ pPair M96 3 (sgn 1 1) b4Lo3.1 b4Hi3.1 := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := fun M hM => by
    dsimp only [initB4, initB4Fn]; exact sb_sumL_eq hM (hre_M M) (sgn 1 1) P5 N5 _ (fl5 _)
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) ^ k = ∑ c ∈ range 8, (sgn 1 1 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [← htf]; exact fl5 _
  exact blk_phase_sound_S18 G hMn hM96 (sgn 1 1) (SA 1 1) initB4 b4S1.1 b4S2.1 b4S3.1 b4S4.1 b4S5.1 b4S67.1 b4Lo0.1 b4Hi0.1 b4Lo1.1 b4Hi1.1 b4Lo2.1 b4Hi2.1 b4Lo3.1 b4Hi3.1 b4S1.2 b4S2.2 b4S3.2 b4S4.2 b4S5.2 b4S67.2 b4Lo0.2 b4Hi0.2 b4Lo1.2 b4Hi1.2 b4Lo2.2 b4Hi2.2 b4Lo3.2 b4Hi3.2 hpow
theorem tpair_5 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 1 1) fullLo_5 fullHi_5 := (block4_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).1
theorem ppair_5_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 1 1) phaseLo_5_0 phaseHi_5_0 := (block4_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.1
theorem ppair_5_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 1 1) phaseLo_5_1 phaseHi_5_1 := (block4_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.1
theorem ppair_5_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 1 1) phaseLo_5_2 phaseHi_5_2 := (block4_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.1
theorem ppair_5_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 1 1) phaseLo_5_3 phaseHi_5_3 := (block4_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {Mn : ℕ} (hMn : Mn = 2 ^ (96 * nodes)) {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) :
    (tPair G Mn (sgn 2 1) b5c0Lo0.1 b5c0Hi0.1 ∧ pPair M96 0 (sgn 2 1) (md (96 * ndS) b5c0Lo0.1) (md (96 * ndS) b5c0Hi0.1) ∧ pPair M96 1 (sgn 2 1) b5c0Lo1.1 b5c0Hi1.1 ∧ pPair M96 2 (sgn 2 1) b5c0Lo2.1 b5c0Hi2.1 ∧ pPair M96 3 (sgn 2 1) b5c0Lo3.1 b5c0Hi3.1) ∧ (tPair G Mn (sgn 3 1) b5c1Lo0.1 b5c1Hi0.1 ∧ pPair M96 0 (sgn 3 1) (md (96 * ndS) b5c1Lo0.1) (md (96 * ndS) b5c1Hi0.1) ∧ pPair M96 1 (sgn 3 1) b5c1Lo1.1 b5c1Hi1.1 ∧ pPair M96 2 (sgn 3 1) b5c1Lo2.1 b5c1Hi2.1 ∧ pPair M96 3 (sgn 3 1) b5c1Lo3.1 b5c1Hi3.1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2 := fun M hM => by
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 2 1) P6 N6 _ (fl6 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 3 1) P7 N7 _ (fl7 _)
    exact QuadraticAlgebra.ext c0 c1
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → (castI (fun x : ℕ => (x : ZMod M)) initB5 ^ k).re = ∑ c ∈ range 8, (sgn 2 1 c : ZMod M) * RK M k c ∧ (castI (fun x : ℕ => (x : ZMod M)) initB5 ^ k).im = ∑ c ∈ range 8, (sgn 3 1 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [← htf]; exact ⟨fl6 _, fl7 _⟩
  exact blk_phase_sound_Qi18 G hMn hM96 (sgn 2 1) (sgn 3 1) (SA 2 1) (SA 3 1) initB5 b5S1.1 b5S2.1 b5S3.1 b5S4.1 b5S5.1 b5S67.1 b5c0Lo0.1 b5c0Hi0.1 b5c0Lo1.1 b5c0Hi1.1 b5c0Lo2.1 b5c0Hi2.1 b5c0Lo3.1 b5c0Hi3.1 b5c1Lo0.1 b5c1Hi0.1 b5c1Lo1.1 b5c1Hi1.1 b5c1Lo2.1 b5c1Hi2.1 b5c1Lo3.1 b5c1Hi3.1 b5S1.2 b5S2.2 b5S3.2 b5S4.2 b5S5.2 b5S67.2 b5c0Lo0.2 b5c0Hi0.2 b5c0Lo1.2 b5c0Hi1.2 b5c0Lo2.2 b5c0Hi2.2 b5c0Lo3.2 b5c0Hi3.2 b5c1Lo0.2 b5c1Hi0.2 b5c1Lo1.2 b5c1Hi1.2 b5c1Lo2.2 b5c1Hi2.2 b5c1Lo3.2 b5c1Hi3.2 hpow
theorem tpair_6 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 2 1) fullLo_6 fullHi_6 := (block5_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).1.1
private theorem ppair_6_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 2 1) (md (96 * ndS) b5c0Lo0.1) (md (96 * ndS) b5c0Hi0.1) := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.1
private theorem ppair_6_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 2 1) b5c0Lo1.1 b5c0Hi1.1 := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.2.1
private theorem ppair_6_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 2 1) b5c0Lo2.1 b5c0Hi2.1 := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.2.2.1
private theorem ppair_6_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 2 1) b5c0Lo3.1 b5c0Hi3.1 := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).1.2.2.2.2
theorem tpair_7 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 3 1) fullLo_7 fullHi_7 := (block5_sound hM96 (M96 := 2 ^ (96 * ndS18)) rfl).2.1
private theorem ppair_7_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 0 (sgn 3 1) (md (96 * ndS) b5c1Lo0.1) (md (96 * ndS) b5c1Hi0.1) := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.1
private theorem ppair_7_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 1 (sgn 3 1) b5c1Lo1.1 b5c1Hi1.1 := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.1
private theorem ppair_7_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 2 (sgn 3 1) b5c1Lo2.1 b5c1Hi2.1 := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2.1
private theorem ppair_7_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS18)) : pPair M96 3 (sgn 3 1) b5c1Lo3.1 b5c1Hi3.1 := (block5_sound (Mn := 2 ^ (96 * nodes)) rfl hM96).2.2.2.2.2

private theorem shortBox_abs_phase (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < ndS) (a : ℕ) :
    |((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (4 * (start + i) + r)| < (2 ^ 86 : ℤ) ∧
    |((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (4 * (start + i) + r)| < (2 ^ 86 : ℤ) :=
  shortBox_abs_phase18 (q := 16) (phi := 8) (by decide) (by decide) r hr i hi a

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q16 {a x : ℕ} (ha : a < 16) (hc : a.Coprime 16) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 16 a x - (x : ℝ) / ((16 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * ndS18) → |A27AIntegerNode.psi 16 a x - (x : ℝ) / ((16 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  set bias86 := oS_D * 2 ^ 86
  have hbias_def : bias86 = ones 96 ndS * 2 ^ 86 := by dsimp only [bias86]; rw [oS_D_eq]
  have hv0 := verifyP0_ok; unfold verifyP0 at hv0
  obtain ⟨loTab0, hlo0_def, hv0⟩ := bindZ_elim hv0
  obtain ⟨hiTab0, hhi0_def, hv0⟩ := bindZ_elim hv0
  have hv1 := verifyP1_ok; unfold verifyP1 at hv1
  obtain ⟨loTab1, hlo1_def, hv1⟩ := bindZ_elim hv1
  obtain ⟨hiTab1, hhi1_def, hv1⟩ := bindZ_elim hv1
  have hv2 := verifyP2_ok; unfold verifyP2 at hv2
  obtain ⟨loTab2, hlo2_def, hv2⟩ := bindZ_elim hv2
  obtain ⟨hiTab2, hhi2_def, hv2⟩ := bindZ_elim hv2
  have hv3 := verifyP3_ok; unfold verifyP3 at hv3
  obtain ⟨loTab3, hlo3_def, hv3⟩ := bindZ_elim hv3
  obtain ⟨hiTab3, hhi3_def, hv3⟩ := bindZ_elim hv3
  have hinv_phase : ∀ (r : ℕ) (pLo pHi : OutN),
      r < 4 →
      castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range ndS18, ((shortLoGen 16 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) →
      castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range ndS18, ((shortHiGen 16 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) →
      md (96 * ndS18) (Nat.add (invOutP pLo (dl a)) (ones 96 ndS18 * 2 ^ 86)) =
        packed 96 ndS18 (fun i => (((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) ∧
      md (96 * ndS18) (Nat.add (invOutP pHi (dl a)) (ones 96 ndS18 * 2 ^ 86)) =
        packed 96 ndS18 (fun i => (((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) := by
    intro r pLo pHi hr hpLo hpHi
    obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
    have hphi : (16 : ℕ).totient = 8 := by decide
    have habsP := fun i hi => shortBox_abs_phase r hr i hi a
    have hinvL : ((invOutP pLo (dl a) : ℕ) : ZMod M96) =
        ∑ i ∈ range ndS18, ((((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
      rw [invOutP_cast hM96.dvd pLo (dl a) hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ (dl a) hc_lt]
      have hsz : (tfQ (ZMod M96)).size = 8 := rfl
      rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
    have hinvH : ((invOutP pHi (dl a) : ℕ) : ZMod M96) =
        ∑ i ∈ range ndS18, ((((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
      rw [invOutP_cast hM96.dvd pHi (dl a) hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ (dl a) hc_lt]
      have hsz : (tfQ (ZMod M96)).size = 8 := rfl
      rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
    exact ⟨unbias_M hM96 (fun i hi => (habsP i hi).1) hinvL, unbias_M hM96 (fun i hi => (habsP i hi).2) hinvH⟩
  have hwrap : ∀ (l0_0 l1_0 l2_0 l3_0 l4_0 l5_0 l6_0 l7_0 h0_0 h1_0 h2_0 h3_0 h4_0 h5_0 h6_0 h7_0 l0_1 l1_1 l2_1 l3_1 l4_1 l5_1 l6_1 l7_1 h0_1 h1_1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 l0_2 l1_2 l2_2 l3_2 l4_2 l5_2 l6_2 l7_2 h0_2 h1_2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 l0_3 l1_3 l2_3 l3_3 l4_3 l5_3 l6_3 l7_3 h0_3 h1_3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3 : ℕ),
      pPair M96 0 (sgn 0 0) l0_0 h0_0 → pPair M96 0 (sgn 1 0) l1_0 h1_0 → pPair M96 0 (sgn 2 0) l2_0 h2_0 → pPair M96 0 (sgn 3 0) l3_0 h3_0 → pPair M96 0 (sgn 0 1) l4_0 h4_0 → pPair M96 0 (sgn 1 1) l5_0 h5_0 → pPair M96 0 (sgn 2 1) l6_0 h6_0 → pPair M96 0 (sgn 3 1) l7_0 h7_0 →
      pPair M96 1 (sgn 0 0) l0_1 h0_1 → pPair M96 1 (sgn 1 0) l1_1 h1_1 → pPair M96 1 (sgn 2 0) l2_1 h2_1 → pPair M96 1 (sgn 3 0) l3_1 h3_1 → pPair M96 1 (sgn 0 1) l4_1 h4_1 → pPair M96 1 (sgn 1 1) l5_1 h5_1 → pPair M96 1 (sgn 2 1) l6_1 h6_1 → pPair M96 1 (sgn 3 1) l7_1 h7_1 →
      pPair M96 2 (sgn 0 0) l0_2 h0_2 → pPair M96 2 (sgn 1 0) l1_2 h1_2 → pPair M96 2 (sgn 2 0) l2_2 h2_2 → pPair M96 2 (sgn 3 0) l3_2 h3_2 → pPair M96 2 (sgn 0 1) l4_2 h4_2 → pPair M96 2 (sgn 1 1) l5_2 h5_2 → pPair M96 2 (sgn 2 1) l6_2 h6_2 → pPair M96 2 (sgn 3 1) l7_2 h7_2 →
      pPair M96 3 (sgn 0 0) l0_3 h0_3 → pPair M96 3 (sgn 1 0) l1_3 h1_3 → pPair M96 3 (sgn 2 0) l2_3 h2_3 → pPair M96 3 (sgn 3 0) l3_3 h3_3 → pPair M96 3 (sgn 0 1) l4_3 h4_3 → pPair M96 3 (sgn 1 1) l5_3 h5_3 → pPair M96 3 (sgn 2 1) l6_3 h6_3 → pPair M96 3 (sgn 3 1) l7_3 h7_3 →
      checkPFull bias86 loTab0 hiTab0 ⟨l0_0, l1_0, l2_0, l3_0, l4_0, l5_0, l6_0, l7_0⟩ ⟨h0_1, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, h7_1⟩ = true →
      checkPFull bias86 loTab1 hiTab1 ⟨l0_1, l1_1, l2_1, l3_1, l4_1, l5_1, l6_1, l7_1⟩ ⟨h0_2, h1_2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2⟩ = true →
      checkPTrunc bias86 loTab2 hiTab2 ⟨l0_2, l1_2, l2_2, l3_2, l4_2, l5_2, l6_2, l7_2⟩ ⟨h0_3, h1_3, h2_3, h3_3, h4_3, h5_3, h6_3, h7_3⟩ = true →
      checkPWrap bias86 loTab3 hiTab3 ⟨l0_3, l1_3, l2_3, l3_3, l4_3, l5_3, l6_3, l7_3⟩ ⟨h0_0, h1_0, h2_0, h3_0, h4_0, h5_0, h6_0, h7_0⟩ = true →
      |A27AIntegerNode.psi 16 a x - (x : ℝ) / ((16 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
    intro l0_0 l1_0 l2_0 l3_0 l4_0 l5_0 l6_0 l7_0 h0_0 h1_0 h2_0 h3_0 h4_0 h5_0 h6_0 h7_0 l0_1 l1_1 l2_1 l3_1 l4_1 l5_1 l6_1 l7_1 h0_1 h1_1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 l0_2 l1_2 l2_2 l3_2 l4_2 l5_2 l6_2 l7_2 h0_2 h1_2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 l0_3 l1_3 l2_3 l3_3 l4_3 l5_3 l6_3 l7_3 h0_3 h1_3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3
      p0_0 p1_0 p2_0 p3_0 p4_0 p5_0 p6_0 p7_0 p0_1 p1_1 p2_1 p3_1 p4_1 p5_1 p6_1 p7_1 p0_2 p1_2 p2_2 p3_2 p4_2 p5_2 p6_2 p7_2 p0_3 p1_3 p2_3 p3_3 p4_3 p5_3 p6_3 p7_3 hchk0 hchk1 hchk2 hchk3
    unfold checkPFull at hchk0 hchk1; unfold checkPTrunc at hchk2; unfold checkPWrap at hchk3
    obtain ⟨hc_lt, _⟩ := dl_spec_all a ha hc
    set c := dl a
    have ha0 := (allRange_eq 6 8 0 _ (by decide)).mp hchk0 c hc_lt
    have ha1 := (allRange_eq 6 8 0 _ (by decide)).mp hchk1 c hc_lt
    have ha2 := (allRange_eq 6 8 0 _ (by decide)).mp hchk2 c hc_lt
    have ha3 := (allRange_eq 6 8 0 _ (by decide)).mp hchk3 c hc_lt
    rw [Nat.zero_add] at ha0 ha1 ha2 ha3
    simp only [Bool.and_eq_true] at ha0 ha1 ha2 ha3
    obtain ⟨hL0, hH0⟩ := ha0; obtain ⟨hL1, hH1⟩ := ha1; obtain ⟨hL2, hH2⟩ := ha2; obtain ⟨hL3, hH3⟩ := ha3
    rw [hbias_def] at hL0 hH0 hL1 hH1 hL2 hH2 hL3 hH3
    have hsh0 := (fun a0 a1 a2 a3 a4 a5 a6 a7 => hinv_phase 0 ⟨l0_0, l1_0, l2_0, l3_0, l4_0, l5_0, l6_0, l7_0⟩ ⟨h0_0, h1_0, h2_0, h3_0, h4_0, h5_0, h6_0, h7_0⟩ (by decide) (Prod.ext (Prod.ext ((a0.1.trans (fl0 _).symm)) (Prod.ext ((a1.1.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.1.trans (fl2 _).symm)) ((a3.1.trans (fl3 _).symm))))) (Prod.ext ((a4.1.trans (fl4 _).symm)) (Prod.ext ((a5.1.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.1.trans (fl6 _).symm)) ((a7.1.trans (fl7 _).symm)))))) (Prod.ext (Prod.ext ((a0.2.trans (fl0 _).symm)) (Prod.ext ((a1.2.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.2.trans (fl2 _).symm)) ((a3.2.trans (fl3 _).symm))))) (Prod.ext ((a4.2.trans (fl4 _).symm)) (Prod.ext ((a5.2.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.2.trans (fl6 _).symm)) ((a7.2.trans (fl7 _).symm))))))) p0_0 p1_0 p2_0 p3_0 p4_0 p5_0 p6_0 p7_0
    have hsh1 := (fun a0 a1 a2 a3 a4 a5 a6 a7 => hinv_phase 1 ⟨l0_1, l1_1, l2_1, l3_1, l4_1, l5_1, l6_1, l7_1⟩ ⟨h0_1, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, h7_1⟩ (by decide) (Prod.ext (Prod.ext ((a0.1.trans (fl0 _).symm)) (Prod.ext ((a1.1.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.1.trans (fl2 _).symm)) ((a3.1.trans (fl3 _).symm))))) (Prod.ext ((a4.1.trans (fl4 _).symm)) (Prod.ext ((a5.1.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.1.trans (fl6 _).symm)) ((a7.1.trans (fl7 _).symm)))))) (Prod.ext (Prod.ext ((a0.2.trans (fl0 _).symm)) (Prod.ext ((a1.2.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.2.trans (fl2 _).symm)) ((a3.2.trans (fl3 _).symm))))) (Prod.ext ((a4.2.trans (fl4 _).symm)) (Prod.ext ((a5.2.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.2.trans (fl6 _).symm)) ((a7.2.trans (fl7 _).symm))))))) p0_1 p1_1 p2_1 p3_1 p4_1 p5_1 p6_1 p7_1
    have hsh2 := (fun a0 a1 a2 a3 a4 a5 a6 a7 => hinv_phase 2 ⟨l0_2, l1_2, l2_2, l3_2, l4_2, l5_2, l6_2, l7_2⟩ ⟨h0_2, h1_2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2⟩ (by decide) (Prod.ext (Prod.ext ((a0.1.trans (fl0 _).symm)) (Prod.ext ((a1.1.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.1.trans (fl2 _).symm)) ((a3.1.trans (fl3 _).symm))))) (Prod.ext ((a4.1.trans (fl4 _).symm)) (Prod.ext ((a5.1.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.1.trans (fl6 _).symm)) ((a7.1.trans (fl7 _).symm)))))) (Prod.ext (Prod.ext ((a0.2.trans (fl0 _).symm)) (Prod.ext ((a1.2.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.2.trans (fl2 _).symm)) ((a3.2.trans (fl3 _).symm))))) (Prod.ext ((a4.2.trans (fl4 _).symm)) (Prod.ext ((a5.2.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.2.trans (fl6 _).symm)) ((a7.2.trans (fl7 _).symm))))))) p0_2 p1_2 p2_2 p3_2 p4_2 p5_2 p6_2 p7_2
    have hsh3 := (fun a0 a1 a2 a3 a4 a5 a6 a7 => hinv_phase 3 ⟨l0_3, l1_3, l2_3, l3_3, l4_3, l5_3, l6_3, l7_3⟩ ⟨h0_3, h1_3, h2_3, h3_3, h4_3, h5_3, h6_3, h7_3⟩ (by decide) (Prod.ext (Prod.ext ((a0.1.trans (fl0 _).symm)) (Prod.ext ((a1.1.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.1.trans (fl2 _).symm)) ((a3.1.trans (fl3 _).symm))))) (Prod.ext ((a4.1.trans (fl4 _).symm)) (Prod.ext ((a5.1.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.1.trans (fl6 _).symm)) ((a7.1.trans (fl7 _).symm)))))) (Prod.ext (Prod.ext ((a0.2.trans (fl0 _).symm)) (Prod.ext ((a1.2.trans (fl1 _).symm)) (QuadraticAlgebra.ext ((a2.2.trans (fl2 _).symm)) ((a3.2.trans (fl3 _).symm))))) (Prod.ext ((a4.2.trans (fl4 _).symm)) (Prod.ext ((a5.2.trans (fl5 _).symm)) (QuadraticAlgebra.ext ((a6.2.trans (fl6 _).symm)) ((a7.2.trans (fl7 _).symm))))))) p0_3 p1_3 p2_3 p3_3 p4_3 p5_3 p6_3 p7_3
    have hlin := linSpec_q16
    have hfitL : ∀ b < S1_nBlks, S1_blkFitS loLineW_q16 b = true := hlin.1
    have hfitH : ∀ b < S1_nBlks, S1_blkFitS hiLineW_q16 b = true := hlin.2.1
    have hlo0_eq : loTab0 = packed 96 ndS (fun m => S1_linAtS loLineW_q16 lastLo0_q16 lastLo1_q16 (4 * m + 0)) := by rw [hlo0_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi0_eq : hiTab0 = packed 96 ndS (fun m => S1_linAtS hiLineW_q16 lastHi0_q16 lastHi1_q16 (4 * m + 0)) := by rw [hhi0_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hlo1_eq : loTab1 = packed 96 ndS (fun m => S1_linAtS loLineW_q16 lastLo0_q16 lastLo1_q16 (4 * m + 1)) := by rw [hlo1_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi1_eq : hiTab1 = packed 96 ndS (fun m => S1_linAtS hiLineW_q16 lastHi0_q16 lastHi1_q16 (4 * m + 1)) := by rw [hhi1_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hlo2_eq : loTab2 = packed 96 (ndS - 1) (fun m => S1_linAtS loLineW_q16 lastLo0_q16 lastLo1_q16 (4 * m + 2)) := by rw [hlo2_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi2_eq : hiTab2 = packed 96 (ndS - 1) (fun m => S1_linAtS hiLineW_q16 lastHi0_q16 lastHi1_q16 (4 * m + 2)) := by rw [hhi2_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hlo3_eq : loTab3 = packed 96 (ndS - 1) (fun m => S1_linAtS loLineW_q16 lastLo0_q16 lastLo1_q16 (4 * m + 3)) := by rw [hlo3_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi3_eq : hiTab3 = packed 96 (ndS - 1) (fun m => S1_linAtS hiLineW_q16 lastHi0_q16 lastHi1_q16 (4 * m + 3)) := by rw [hhi3_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hfitP : ∀ r < 4,
        Fits 96 ndS (fun i => (((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) ∧
        Fits 96 ndS (fun i => (((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) := fun r hr =>
      ⟨fun i hi => by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).1; dsimp only; omega,
       fun i hi => by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).2; dsimp only; omega⟩
    have hhalfP : ∀ r < 4, ∀ i < ndS,
        (((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat < A27ACompare.half ∧
        (((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat < A27ACompare.half := fun r hr i hi =>
      ⟨by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).1; change _ < 2 ^ 95; omega,
       by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).2; change _ < 2 ^ 95; omega⟩
    rw [hlo0_eq, hsh0.1] at hL0
    rw [hhi0_eq, hsh1.2] at hH0
    rw [hlo1_eq, hsh1.1] at hL1
    rw [hhi1_eq, hsh2.2] at hH1
    rw [hlo2_eq, hsh2.1, packed_trunc_96 (by decide : 1 ≤ ndS) _ (hfitP 2 (by decide)).1] at hL2
    rw [hhi2_eq, hsh3.2, packed_trunc_96 (by decide : 1 ≤ ndS) _ (hfitP 3 (by decide)).2] at hH2
    rw [hlo3_eq, hsh3.1, packed_trunc_96 (by decide : 1 ≤ ndS) _ (hfitP 3 (by decide)).1] at hL3
    rw [hhi3_eq, hsh0.2, packed_tail_96 (by decide : 1 ≤ ndS) _ (hfitP 0 (by decide)).2] at hH3
    have hLoPt : ∀ k < nodes1 - 1, S1_linAtS loLineW_q16 lastLo0_q16 lastLo1_q16 k ≤ (((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (start1 + k) + (2 ^ 86 : ℤ)).toNat := by
      intro k hk; set m := k / 4; set r0 := k % 4
      have hkr : k = 4 * m + r0 := by omega
      have hr0_lt : r0 < 4 := Nat.mod_lt k (by decide)
      interval_cases r0
      · have hm : m < ndS := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 0) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 0 (by decide) j hj).1) hL0 hm
        rw [show 4 * m + 0 = k by omega, show 4 * (start + m) + 0 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 1) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 1 (by decide) j hj).1) hL1 hm
        rw [show 4 * m + 1 = k by omega, show 4 * (start + m) + 1 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 2) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 2 (by decide) j (by omega)).1) hL2 hm
        rw [show 4 * m + 2 = k by omega, show 4 * (start + m) + 2 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 3) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 3 (by decide) j (by omega)).1) hL3 hm
        rw [show 4 * m + 3 = k by omega, show 4 * (start + m) + 3 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
    have hHiPt : ∀ k < nodes1 - 1, (((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (start1 + (k + 1)) + (2 ^ 86 : ℤ)).toNat ≤ S1_linAtS hiLineW_q16 lastHi0_q16 lastHi1_q16 k := by
      intro k hk; set m := k / 4; set r0 := k % 4
      have hkr : k = 4 * m + r0 := by omega
      have hr0_lt : r0 < 4 := Nat.mod_lt k (by decide)
      interval_cases r0
      · have hm : m < ndS := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 1 (by decide) j hj).2) (fun j hj => hlin.2.2.2.1 (4 * j + 0) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) hH0 hm
        rw [show 4 * m + 0 = k by omega, show 4 * (start + m) + 1 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 2 (by decide) j hj).2) (fun j hj => hlin.2.2.2.1 (4 * j + 1) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) hH1 hm
        rw [show 4 * m + 1 = k by omega, show 4 * (start + m) + 2 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 3 (by decide) j (by omega)).2) (fun j hj => hlin.2.2.2.1 (4 * j + 2) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) hH2 hm
        rw [show 4 * m + 2 = k by omega, show 4 * (start + m) + 3 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, ndS18, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 0 (by decide) (j + 1) (by omega)).2) (fun j hj => hlin.2.2.2.1 (4 * j + 3) (by dsimp only [ndS, ndS18, nodes1] at hj ⊢; omega)) hH3 hm
        rw [show 4 * m + 3 = k by omega, show 4 * (start + (m + 1)) + 0 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
    have habs : ∀ k < nodes1, |((16 : ℕ).totient : ℤ) * shortLoGen 16 B0 logBin a (start1 + k)| < (2 ^ 86 : ℤ) ∧
        |((16 : ℕ).totient : ℤ) * shortHiGen 16 B0 logBin a (start1 + k)| < (2 ^ 86 : ℤ) := fun k hk =>
      shortBox1_abs_q 16 8 (by decide) (by decide) k hk a
    have hsound : ∀ k < nodes1, A27AScale17Boxes.Contains
        (boxWith 2 1 16 29 6 (start1 + k) (allNonzeroDivs B0 (nodeX1 k)).card (sumLogDivs (allNonzeroDivs B0 (nodeX1 k)))
          (shortLoGen 16 B0 logBin a (start1 + k)) (shortHiGen 16 B0 logBin a (start1 + k)) (center B0 (nodeX1 k)))
        ((den 2 16 : ℝ) * A27AIntegerNode.psi 16 a (nodeX1 k)) := fun k hk => by
      have hs := sound18 (q := 16) (E := 29) (E0 := 6) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX1_ge_3 hk) (nodeX1_lt_29_8 hk)
      dsimp only at hs
      rw [logBin_nodeX1 hk, (shortBox18_eq 16 B0 a _).1, (shortBox18_eq 16 B0 a _).2] at hs
      exact hs
    exact interval_of_pointwise_bound (s := 2) (shMul := 1) (q := 16) (E := 29) (E0 := 6) (a := a) (nd := nodes1)
      (xNode := nodeX1) (jNode := fun k => start1 + k)
      (nzNode := fun k => (allNonzeroDivs B0 (nodeX1 k)).card)
      (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX1 k)))
      (cNode := fun k => center B0 (nodeX1 k))
      (by decide) (by decide) (by decide) (by decide) nodeX1_0_le nodeX1_last_ge hsound habs
      hlin.2.2.2.2.1 hlin.2.2.2.2.2 hLoPt hHiPt hx10 hx11
  exact hwrap (md (96 * ndS) b0Lo0.1) (md (96 * ndS) b1Lo0.1) (md (96 * ndS) b2c0Lo0.1) (md (96 * ndS) b2c1Lo0.1) (md (96 * ndS) b3Lo0.1) (md (96 * ndS) b4Lo0.1) (md (96 * ndS) b5c0Lo0.1) (md (96 * ndS) b5c1Lo0.1) (md (96 * ndS) b0Hi0.1) (md (96 * ndS) b1Hi0.1) (md (96 * ndS) b2c0Hi0.1) (md (96 * ndS) b2c1Hi0.1) (md (96 * ndS) b3Hi0.1) (md (96 * ndS) b4Hi0.1) (md (96 * ndS) b5c0Hi0.1) (md (96 * ndS) b5c1Hi0.1) b0Lo1.1 b1Lo1.1 b2c0Lo1.1 b2c1Lo1.1 b3Lo1.1 b4Lo1.1 b5c0Lo1.1 b5c1Lo1.1 b0Hi1.1 b1Hi1.1 b2c0Hi1.1 b2c1Hi1.1 b3Hi1.1 b4Hi1.1 b5c0Hi1.1 b5c1Hi1.1 b0Lo2.1 b1Lo2.1 b2c0Lo2.1 b2c1Lo2.1 b3Lo2.1 b4Lo2.1 b5c0Lo2.1 b5c1Lo2.1 b0Hi2.1 b1Hi2.1 b2c0Hi2.1 b2c1Hi2.1 b3Hi2.1 b4Hi2.1 b5c0Hi2.1 b5c1Hi2.1 b0Lo3.1 b1Lo3.1 b2c0Lo3.1 b2c1Lo3.1 b3Lo3.1 b4Lo3.1 b5c0Lo3.1 b5c1Lo3.1 b0Hi3.1 b1Hi3.1 b2c0Hi3.1 b2c1Hi3.1 b3Hi3.1 b4Hi3.1 b5c0Hi3.1 b5c1Hi3.1 (ppair_0_0 hM96) (ppair_1_0 hM96) (ppair_2_0 hM96) (ppair_3_0 hM96) (ppair_4_0 hM96) (ppair_5_0 hM96) (ppair_6_0 hM96) (ppair_7_0 hM96) (ppair_0_1 hM96) (ppair_1_1 hM96) (ppair_2_1 hM96) (ppair_3_1 hM96) (ppair_4_1 hM96) (ppair_5_1 hM96) (ppair_6_1 hM96) (ppair_7_1 hM96) (ppair_0_2 hM96) (ppair_1_2 hM96) (ppair_2_2 hM96) (ppair_3_2 hM96) (ppair_4_2 hM96) (ppair_5_2 hM96) (ppair_6_2 hM96) (ppair_7_2 hM96) (ppair_0_3 hM96) (ppair_1_3 hM96) (ppair_2_3 hM96) (ppair_3_3 hM96) (ppair_4_3 hM96) (ppair_5_3 hM96) (ppair_6_3 hM96) (ppair_7_3 hM96) hv0 hv1 hv2 hv3

end Q16

theorem bound_q16 {a x : ℕ} (ha : a < 16) (hc : a.Coprime 16) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 16 a x - (x : ℝ) / ((16 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q16.bound_q16 ha hc hx10 hx11

end
end A27AMod16
