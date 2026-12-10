import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.BanksB
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod56
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D10
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D11

namespace A27AMod7284
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale17Edges A27AModCommon A27AHist17

noncomputable section
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q72 : ℕ := A27AModData.loLineW_q72
private def hiLineW_q72 : ℕ := A27AModData.hiLineW_q72
private def lastLoV_q72 : ℕ := 77371244716243906270225148
private def lastHiV_q72 : ℕ := 77371244718982560988495056

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q72_chkLast_ok : chkLastS 1 1 45 9 24 regW39 lastLoV_q72 lastHiV_q72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q72_chkBlk_0 : chkChunkS 7 74 0 1 1 45 9 24 regW39 loLineW_q72 hiLineW_q72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q72_chkBlk_1 : chkChunkS 7 74 74 1 1 45 9 24 regW39 loLineW_q72 hiLineW_q72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q72_chkBlk_2 : chkChunkS 7 74 148 1 1 45 9 24 regW39 loLineW_q72 hiLineW_q72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q72_chkBlk_3 : chkChunkS 7 73 222 1 1 45 9 24 regW39 loLineW_q72 hiLineW_q72 = true := by decide +kernel

private theorem q72_chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 45 9 24 regW39 loLineW_q72 hiLineW_q72 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) q72_chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) q72_chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) q72_chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) q72_chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q72 : LinSpec 72 45 9 loLineW_q72 hiLineW_q72 lastLoV_q72 lastHiV_q72 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 72) (qMulV := 1) (cMulV := 1) (E := 45) (E0 := 9) (phi := 24)
    (regW := regW39) (loLineW := loLineW_q72) (hiLineW := hiLineW_q72) (lastLoV := lastLoV_q72) (lastHiV := lastHiV_q72)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    q72_chkBlk_all q72_chkLast_ok

private def loLineW_q84 : ℕ := A27AModData.loLineW_q84
private def hiLineW_q84 : ℕ := A27AModData.hiLineW_q84
private def lastLoV_q84 : ℕ := 77371244716197874134343388
private def lastHiV_q84 : ℕ := 77371244719028593225983216

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q84_chkLast_ok : chkLastS 1 1 27 8 24 regW39 lastLoV_q84 lastHiV_q84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q84_chkBlk_0 : chkChunkS 7 74 0 1 1 27 8 24 regW39 loLineW_q84 hiLineW_q84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q84_chkBlk_1 : chkChunkS 7 74 74 1 1 27 8 24 regW39 loLineW_q84 hiLineW_q84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q84_chkBlk_2 : chkChunkS 7 74 148 1 1 27 8 24 regW39 loLineW_q84 hiLineW_q84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q84_chkBlk_3 : chkChunkS 7 73 222 1 1 27 8 24 regW39 loLineW_q84 hiLineW_q84 = true := by decide +kernel

private theorem q84_chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 27 8 24 regW39 loLineW_q84 hiLineW_q84 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) q84_chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) q84_chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) q84_chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) q84_chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q84 : LinSpec 84 27 8 loLineW_q84 hiLineW_q84 lastLoV_q84 lastHiV_q84 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 84) (qMulV := 1) (cMulV := 1) (E := 27) (E0 := 8) (phi := 24)
    (regW := regW39) (loLineW := loLineW_q84) (hiLineW := hiLineW_q84) (lastLoV := lastLoV_q84) (lastHiV := lastHiV_q84)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    q84_chkBlk_all q84_chkLast_ok

namespace Q72

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 72
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 5 29 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 13 61 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 17 17 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 7 31 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 11 59 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 19 19 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 72 23 47 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 72 79560 [5, 13, 17] 768 221592 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 72) (t : ℝ) :
    A27ADensity.points 72 (12 * A27ALogShort.wheel) a t = A27ADensity.points 72 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 12 ∣ 72)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 72 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (72 : ℕ).totient)) (45 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 72 72 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 72 360 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 72 4680 rank2Q :=
    A27AEndpointRank.extend (p := 13) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 72 79560 rank3Q :=
    A27AEndpointRank.extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have hb0 : A27ADensity.ErrorBound 72 79560 ((768 : ℝ) / 79560) ((221592 : ℝ) / 79560) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h3
      (fastScanW_sound (W := 32) (d := 14) (ps := [5, 13, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 7) (by decide : (7 : ℕ).Coprime 79560)
    (by decide : (7 : ℕ).Coprime 72) (by decide +kernel : A27ADensity.Invertible 72 7) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 556920)
    (by decide : (11 : ℕ).Coprime 72) (by decide +kernel : A27ADensity.Invertible 72 11) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 6126120)
    (by decide : (19 : ℕ).Coprime 72) (by decide +kernel : A27ADensity.Invertible 72 19) hb2
  have hb4 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 116396280)
    (by decide : (23 : ℕ).Coprime 72) (by decide +kernel : A27ADensity.Invertible 72 23) hb3
  have hW : 116396280 * 23 = 12 * A27ALogShort.wheel := by decide
  rw [hW] at hb4
  have hphi : (72 : ℕ).totient = 24 := by decide
  have hrho : ((768 : ℝ) / 79560) * (1 - 1 / (7 : ℝ)) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (72 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (2 * (((221592 : ℝ) / 79560))))) ≤ (45 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb4 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 72).all fun a => !decide (a.Coprime 72) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 24) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 9 * (A27ALogShort.wheel * 24))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 72 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (72 : ℕ).totient)) (9 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 72 72 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 72 360 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 72 4680 rank2Q :=
    A27AEndpointRank.extend (p := 13) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 72 79560 rank3Q :=
    A27AEndpointRank.extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 72 556920 rank4Q :=
    A27AEndpointRank.extend (p := 7) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 72 6126120 rank5Q :=
    A27AEndpointRank.extend (p := 11) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 72 116396280 rank6Q :=
    A27AEndpointRank.extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 72 2677114440 rank7Q :=
    A27AEndpointRank.extend (p := 23) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 2677114440 = 12 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 72 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 24)) (E0 := 9) (by decide) hrw ep_ok
  have hphi : (72 : ℕ).totient = 24 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 49, 25, 17, 41, 65, 37, 13, 61, 53, 5, 29, 55, 31, 7, 71, 23, 47, 19, 67, 43, 35, 59, 11]
private def dlList : List ℕ := [0, 0, 0, 0, 0, 10, 0, 14, 0, 0, 0, 23, 0, 7, 0, 0, 0, 3, 0, 18, 0, 0, 0, 16, 0, 2, 0, 0, 0, 11, 0, 13, 0, 0, 0, 21, 0, 6, 0, 0, 0, 4, 0, 20, 0, 0, 0, 17, 0, 1, 0, 0, 0, 9, 0, 12, 0, 0, 0, 22, 0, 8, 0, 0, 0, 5, 0, 19, 0, 0, 0, 15]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 3 + b % 3) % 3) + 3 * (((a / 3) % 2 + (b / 3) % 2) % 2) + 6 * (((a / 6) % 2 + (b / 6) % 2) % 2) + 12 * ((a / 12 + b / 12) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 3 (cdivP 2 (cdivP 2 (cdivP 2 ((fun _ _ => 0)))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T2 (T3 (S))))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage3 _) (comp (stage2 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S)))))
private def sgn (a0 a1 a2 a3 c : ℕ) : ℤ := e3 a0 (c % 3) * e2 a1 ((c / 3) % 2) * e2 a2 ((c / 6) % 2) * e2 a3 (c / 12)
private theorem sgn_abs (a0 a1 a2 a3 c : ℕ) (h0 : a0 < 3) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (hc : c < 24) :
    |sgn a0 a1 a2 a3 c| ≤ 1 := by
  unfold sgn
  have h0' : |e3 a0 (c % 3)| ≤ 1 := e3_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 3) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 ((c / 6) % 2)| ≤ 1 := e2_abs a2 h2 _ (Nat.mod_lt _ (by decide))
  have h3' : |e2 a3 (c / 12)| ≤ 1 := e2_abs a3 h3 _ (by omega)
  rw [abs_mul, abs_mul, abs_mul]
  have h01 : |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e3 a0 (c % 3))]
  have h01n : 0 ≤ |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h012 : |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| * |e2 a2 ((c / 6) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e2 a2 ((c / 6) % 2))]
  have h012n : 0 ≤ |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| * |e2 a2 ((c / 6) % 2)| := mul_nonneg h01n (abs_nonneg _)
  nlinarith [abs_nonneg (e2 a3 (c / 12))]
private def slotIdx : List ℕ := [24, 40, 32, 29, 37, 45, 36, 28, 44, 41, 25, 33, 42, 34, 26, 47, 31, 39, 30, 46, 38, 35, 43, 27]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er16 : E_72 31 := by refine ⟨?v, haveI _x : ?v = expRowB (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er17 : E_72 39 := by refine ⟨?v, haveI _x : ?v = expRowB (39) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er18 : E_72 30 := by refine ⟨?v, haveI _x : ?v = expRowB (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er19 : E_72 46 := by refine ⟨?v, haveI _x : ?v = expRowB (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er20 : E_72 38 := by refine ⟨?v, haveI _x : ?v = expRowB (38) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er21 : E_72 35 := by refine ⟨?v, haveI _x : ?v = expRowB (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er22 : E_72 43 := by refine ⟨?v, haveI _x : ?v = expRowB (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er23 : E_72 27 := by refine ⟨?v, haveI _x : ?v = expRowB (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private noncomputable def rowExp : ℕ → ℕ
  | 0 => er0.1
  | 1 => er1.1
  | 2 => er2.1
  | 3 => er3.1
  | 4 => er4.1
  | 5 => er5.1
  | 6 => er6.1
  | 7 => er7.1
  | 8 => er8.1
  | 9 => er9.1
  | 10 => er10.1
  | 11 => er11.1
  | 12 => er12.1
  | 13 => er13.1
  | 14 => er14.1
  | 15 => er15.1
  | 16 => er16.1
  | 17 => er17.1
  | 18 => er18.1
  | 19 => er19.1
  | 20 => er20.1
  | 21 => er21.1
  | 22 => er22.1
  | 23 => er23.1
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 24 → rowExp c = expRowB (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | _ + 24, h => absurd h (by omega)

private structure OutN where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  f8 : ℕ
  f9 : ℕ
  f10 : ℕ
  f11 : ℕ
  f12 : ℕ
  f13 : ℕ
  f14 : ℕ
  f15 : ℕ
  f16 : ℕ
  f17 : ℕ
  f18 : ℕ
  f19 : ℕ
  f20 : ℕ
  f21 : ℕ
  f22 : ℕ
  f23 : ℕ

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  ((((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩), (((x.f3 : ℕ) : ZMod M96), ⟨((x.f4 : ℕ) : ZMod M96), ((x.f5 : ℕ) : ZMod M96)⟩)), ((((x.f6 : ℕ) : ZMod M96), ⟨((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96)⟩), (((x.f9 : ℕ) : ZMod M96), ⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩))), (((((x.f12 : ℕ) : ZMod M96), ⟨((x.f13 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96)⟩), (((x.f15 : ℕ) : ZMod M96), ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩)), ((((x.f18 : ℕ) : ZMod M96), ⟨((x.f19 : ℕ) : ZMod M96), ((x.f20 : ℕ) : ZMod M96)⟩), (((x.f21 : ℕ) : ZMod M96), ⟨((x.f22 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96)⟩))))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 j : ℕ) : ℕ :=
  if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if j = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 3; let j1 := c / 3 % 2; let j2 := c / 6 % 2; let j3 := c / 12
  bindZ ((E2_invOut j1 (E2_invOut j2 (E2_invOut j3 x.f0 x.f12) (E2_invOut j3 x.f6 x.f18)) (E2_invOut j2 (E2_invOut j3 x.f3 x.f15) (E2_invOut j3 x.f9 x.f21)))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 (E2_invOut j3 x.f1 x.f13) (E2_invOut j3 x.f7 x.f19)) (E2_invOut j2 (E2_invOut j3 x.f4 x.f16) (E2_invOut j3 x.f10 x.f22)))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 (E2_invOut j3 x.f2 x.f14) (E2_invOut j3 x.f8 x.f20)) (E2_invOut j2 (E2_invOut j3 x.f5 x.f17) (E2_invOut j3 x.f11 x.f23)))) fun y2 =>
  invInner_invOut y0 y1 y2 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 j : ℕ) (hj : j < 3) :
    ((invInner_invOut y0 y1 y2 j : ℕ) : ZMod M96) = (stage3 (ZMod M96)).inv ((y0 : ZMod M96), ⟨(y1 : ZMod M96), (y2 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage3
  simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 24) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 3 < 3 := Nat.mod_lt c (by decide)
  have hj1 : c / 3 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 6 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdiv2 : c / 3 / 2 = c / 6 := Nat.div_div_eq_div_mul c 3 2
  have hj3 : c / 12 < 2 := by omega
  have hdiv3 : c / 6 / 2 = c / 12 := Nat.div_div_eq_div_mul c 6 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage3 (ZMod M96)).n = 3 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ (c % 3) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2, hdiv3]
  interval_cases (c / 12) <;> interval_cases (c / 6 % 2) <;> interval_cases (c / 3 % 2) <;> (refine Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def P1 : List ℕ := [0,3,6,9,12,15,18,21]
private def N1 : List ℕ := [2,5,8,11,14,17,20,23]
private def P2 : List ℕ := [1,4,7,10,13,16,19,22]
private def N2 : List ℕ := [2,5,8,11,14,17,20,23]
private def P3 : List ℕ := [0,1,2,6,7,8,12,13,14,18,19,20]
private def N3 : List ℕ := [3,4,5,9,10,11,15,16,17,21,22,23]
private def P4 : List ℕ := [0,5,6,11,12,17,18,23]
private def N4 : List ℕ := [2,3,8,9,14,15,20,21]
private def P5 : List ℕ := [1,5,7,11,13,17,19,23]
private def N5 : List ℕ := [2,4,8,10,14,16,20,22]
private def P6 : List ℕ := [0,1,2,3,4,5,12,13,14,15,16,17]
private def N6 : List ℕ := [6,7,8,9,10,11,18,19,20,21,22,23]
private def P7 : List ℕ := [0,3,8,11,12,15,20,23]
private def N7 : List ℕ := [2,5,6,9,14,17,18,21]
private def P8 : List ℕ := [1,4,8,11,13,16,20,23]
private def N8 : List ℕ := [2,5,7,10,14,17,19,22]
private def P9 : List ℕ := [0,1,2,9,10,11,12,13,14,21,22,23]
private def N9 : List ℕ := [3,4,5,6,7,8,15,16,17,18,19,20]
private def P10 : List ℕ := [0,5,8,9,12,17,20,21]
private def N10 : List ℕ := [2,3,6,11,14,15,18,23]
private def P11 : List ℕ := [1,5,8,10,13,17,20,22]
private def N11 : List ℕ := [2,4,7,11,14,16,19,23]
private def P12 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
private def N12 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23]
private def P13 : List ℕ := [0,3,6,9,14,17,20,23]
private def N13 : List ℕ := [2,5,8,11,12,15,18,21]
private def P14 : List ℕ := [1,4,7,10,14,17,20,23]
private def N14 : List ℕ := [2,5,8,11,13,16,19,22]
private def P15 : List ℕ := [0,1,2,6,7,8,15,16,17,21,22,23]
private def N15 : List ℕ := [3,4,5,9,10,11,12,13,14,18,19,20]
private def P16 : List ℕ := [0,5,6,11,14,15,20,21]
private def N16 : List ℕ := [2,3,8,9,12,17,18,23]
private def P17 : List ℕ := [1,5,7,11,14,16,20,22]
private def N17 : List ℕ := [2,4,8,10,13,17,19,23]
private def P18 : List ℕ := [0,1,2,3,4,5,18,19,20,21,22,23]
private def N18 : List ℕ := [6,7,8,9,10,11,12,13,14,15,16,17]
private def P19 : List ℕ := [0,3,8,11,14,17,18,21]
private def N19 : List ℕ := [2,5,6,9,12,15,20,23]
private def P20 : List ℕ := [1,4,8,11,14,17,19,22]
private def N20 : List ℕ := [2,5,7,10,13,16,20,23]
private def P21 : List ℕ := [0,1,2,9,10,11,15,16,17,18,19,20]
private def N21 : List ℕ := [3,4,5,6,7,8,12,13,14,21,22,23]
private def P22 : List ℕ := [0,5,8,9,14,15,18,23]
private def N22 : List ℕ := [2,3,6,11,12,17,20,21]
private def P23 : List ℕ := [1,5,8,10,14,16,19,23]
private def N23 : List ℕ := [2,4,7,11,13,17,20,22]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1.1 = ∑ c ∈ range 24, (sgn 0 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.1.2.re = ∑ c ∈ range 24, (sgn 1 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.1.2.im = ∑ c ∈ range 24, (sgn 2 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.1 = ∑ c ∈ range 24, (sgn 0 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.2.re = ∑ c ∈ range 24, (sgn 1 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.1.2.2.im = ∑ c ∈ range 24, (sgn 2 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.2.1.1 = ∑ c ∈ range 24, (sgn 0 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.2.1.2.re = ∑ c ∈ range 24, (sgn 1 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.2.1.2.im = ∑ c ∈ range 24, (sgn 2 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.2.2.1 = ∑ c ∈ range 24, (sgn 0 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).1.2.2.2.re = ∑ c ∈ range 24, (sgn 1 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).1.2.2.2.im = ∑ c ∈ range 24, (sgn 2 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).2.1.1.1 = ∑ c ∈ range 24, (sgn 0 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 1) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).2.1.1.2.re = ∑ c ∈ range 24, (sgn 1 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 1) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).2.1.1.2.im = ∑ c ∈ range 24, (sgn 2 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 1) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).2.1.2.1 = ∑ c ∈ range 24, (sgn 0 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 1) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).2.1.2.2.re = ∑ c ∈ range 24, (sgn 1 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 1) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).2.1.2.2.im = ∑ c ∈ range 24, (sgn 2 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 1) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).2.2.1.1 = ∑ c ∈ range 24, (sgn 0 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 1) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).2.2.1.2.re = ∑ c ∈ range 24, (sgn 1 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 1) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P19, N19, List.sum_cons]; ring
private theorem fl20 (u : ℕ → S) : (fw u).2.2.1.2.im = ∑ c ∈ range 24, (sgn 2 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 1) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P20, N20, List.sum_cons]; ring
private theorem fl21 (u : ℕ → S) : (fw u).2.2.2.1 = ∑ c ∈ range 24, (sgn 0 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 1) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P21, N21, List.sum_cons]; ring
private theorem fl22 (u : ℕ → S) : (fw u).2.2.2.2.re = ∑ c ∈ range 24, (sgn 1 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P22, N22, List.sum_cons]; ring
private theorem fl23 (u : ℕ → S) : (fw u).2.2.2.2.im = ∑ c ∈ range 24, (sgn 2 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P23, N23, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 24 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def initB1Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2))
private noncomputable def initB1 : (ℕ × ℕ) := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk1 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB1) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB2Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P3) (sumL r N3)
private noncomputable def initB2 : ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk2 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB3Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P4) (sumL r N4), sb (24 * len 2) (sumL r P5) (sumL r N5))
private noncomputable def initB3 : (ℕ × ℕ) := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk3 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8))
private noncomputable def initB5 : (ℕ × ℕ) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk5 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB5) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P9) (sumL r N9)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11))
private noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk7 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB9Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P13) (sumL r N13), sb (24 * len 2) (sumL r P14) (sumL r N14))
private noncomputable def initB9 : (ℕ × ℕ) := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB10Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P15) (sumL r N15)
private noncomputable def initB10 : ℕ := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB11Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P16) (sumL r N16), sb (24 * len 2) (sumL r P17) (sumL r N17))
private noncomputable def initB11 : (ℕ × ℕ) := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk11 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB11) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB13Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P19) (sumL r N19), sb (24 * len 2) (sumL r P20) (sumL r N20))
private noncomputable def initB13 : (ℕ × ℕ) := initB13Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk13 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB14Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P21) (sumL r N21)
private noncomputable def initB14 : ℕ := initB14Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk14 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB15Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P22) (sumL r N22), sb (24 * len 2) (sumL r P23) (sumL r N23))
private noncomputable def initB15 : (ℕ × ℕ) := initB15Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk15 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) := (by conv => rhs; whnf); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q72 lastLoV_q72) fun loTab =>
  bindZ (buildLinTabS hiLineW_q72 lastHiV_q72) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨A27AMod56.Q56.fullLo_0, (blkL blk1.1 0), (blkL blk1.1 1), (blkL blk2.1 0), (blkL blk3.1 0), (blkL blk3.1 1), A27AMod56.Q56.fullLo_6, (blkL blk5.1 0), (blkL blk5.1 1), (blkL blk6.1 0), (blkL blk7.1 0), (blkL blk7.1 1), A27AMod56.Q56.fullLo_3, (blkL blk9.1 0), (blkL blk9.1 1), (blkL blk10.1 0), (blkL blk11.1 0), (blkL blk11.1 1), A27AMod56.Q56.fullLo_9, (blkL blk13.1 0), (blkL blk13.1 1), (blkL blk14.1 0), (blkL blk15.1 0), (blkL blk15.1 1)⟩ ⟨A27AMod56.Q56.fullHi_0, (blkH blk1.1 0), (blkH blk1.1 1), (blkH blk2.1 0), (blkH blk3.1 0), (blkH blk3.1 1), A27AMod56.Q56.fullHi_6, (blkH blk5.1 0), (blkH blk5.1 1), (blkH blk6.1 0), (blkH blk7.1 0), (blkH blk7.1 1), A27AMod56.Q56.fullHi_3, (blkH blk9.1 0), (blkH blk9.1 1), (blkH blk10.1 0), (blkH blk11.1 0), (blkH blk11.1 1), A27AMod56.Q56.fullHi_9, (blkH blk13.1 0), (blkH blk13.1 1), (blkH blk14.1 0), (blkH blk15.1 0), (blkH blk15.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 72 :=
  mkGroupSpec 24 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 24, res c < 72 := G.res_lt
private theorem dl_spec_all : ∀ r < 72, r.Coprime 72 → dl r < 24 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 a3 : ℕ) (h0 : a0 < 3 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) (h3 : a3 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 a3 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 a3 c h0 h1 h2 h3 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 24) :
    rowExp c = packed 24 n1 (fun i => count 72 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 24 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsB.length ∧ unitSlotsB.getD (slotIdx.getD j 0) 0 = 56 + res j)) = true := by decide
  have hm := (allRange_eq 6 24 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowB_eq_packed (slotIdx.getD c 0) 72 56 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q72 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 24) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 72 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 24, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk



private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 0) A27AMod56.Q56.fullLo_0 A27AMod56.Q56.fullHi_0 := by
  have hp0 : tPair G M96 (sgn 0 0 0 0) A27AMod56.Q56.fullLo_0 A27AMod56.Q56.fullHi_0 := by
    have hs := A27AMod56.Q56.tpair_0 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 8 ∣ 56) (by decide : 8 ∣ 72) (A27AMod56.Q56.sgn 0 0 0 0) (sgn 0 0 0 0) (fun r => ([0, 1, 0, 1, 0, 1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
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
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB2 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.1 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0 0) P3 N3 _ (fl3 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0 0) (SA 0 1 0 0) initB2 blk2.1 blk2.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl3 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0 0) (blkL blk3.1 0) (blkH blk3.1 0) ∧ tPair G M96 (sgn 2 1 0 0) (blkL blk3.1 1) (blkH blk3.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0 0) P4 N4 _ (fl4 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0 0) P5 N5 _ (fl5 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 0 0) (sgn 2 1 0 0) (SA 1 1 0 0) (SA 2 1 0 0) initB3 blk3.1 blk3.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl4 _, fl5 _⟩
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1 0) A27AMod56.Q56.fullLo_6 A27AMod56.Q56.fullHi_6 := by
  have hp0 : tPair G M96 (sgn 0 0 1 0) A27AMod56.Q56.fullLo_6 A27AMod56.Q56.fullHi_6 := by
    have hs := A27AMod56.Q56.tpair_6 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 8 ∣ 56) (by decide : 8 ∣ 72) (A27AMod56.Q56.sgn 0 0 1 0) (sgn 0 0 1 0) (fun r => ([0, 1, 0, -1, 0, -1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1 0) (blkL blk5.1 0) (blkH blk5.1 0) ∧ tPair G M96 (sgn 2 0 1 0) (blkL blk5.1 1) (blkH blk5.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1 0) P7 N7 _ (fl7 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1 0) P8 N8 _ (fl8 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1 0) (sgn 2 0 1 0) (SA 1 0 1 0) (SA 2 0 1 0) initB5 blk5.1 blk5.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl7 _, fl8 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1 0) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1 0) P9 N9 _ (fl9 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1 0) (SA 0 1 1 0) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl9 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1 0) (blkL blk7.1 0) (blkH blk7.1 0) ∧ tPair G M96 (sgn 2 1 1 0) (blkL blk7.1 1) (blkH blk7.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1 0) P10 N10 _ (fl10 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1 0) P11 N11 _ (fl11 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1 0) (sgn 2 1 1 0) (SA 1 1 1 0) (SA 2 1 1 0) initB7 blk7.1 blk7.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl10 _, fl11 _⟩
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 1) A27AMod56.Q56.fullLo_3 A27AMod56.Q56.fullHi_3 := by
  have hp0 : tPair G M96 (sgn 0 0 0 1) A27AMod56.Q56.fullLo_3 A27AMod56.Q56.fullHi_3 := by
    have hs := A27AMod56.Q56.tpair_3 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 8 ∣ 56) (by decide : 8 ∣ 72) (A27AMod56.Q56.sgn 0 1 0 0) (sgn 0 0 0 1) (fun r => ([0, 1, 0, -1, 0, 1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0 1) (blkL blk9.1 0) (blkH blk9.1 0) ∧ tPair G M96 (sgn 2 0 0 1) (blkL blk9.1 1) (blkH blk9.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB9 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1.2 := by
    intro M hM
    dsimp only [initB9, initB9Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0 1) P13 N13 _ (fl13 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0 1) P14 N14 _ (fl14 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 0 1) (sgn 2 0 0 1) (SA 1 0 0 1) (SA 2 0 0 1) initB9 blk9.1 blk9.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl13 _, fl14 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0 1) (blkL blk10.1 0) (blkH blk10.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB10 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.1 := by
    intro M hM
    dsimp only [initB10, initB10Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0 1) P15 N15 _ (fl15 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0 1) (SA 0 1 0 1) initB10 blk10.1 blk10.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl15 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0 1) (blkL blk11.1 0) (blkH blk11.1 0) ∧ tPair G M96 (sgn 2 1 0 1) (blkL blk11.1 1) (blkH blk11.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB11 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2 := by
    intro M hM
    dsimp only [initB11, initB11Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0 1) P16 N16 _ (fl16 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0 1) P17 N17 _ (fl17 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 0 1) (sgn 2 1 0 1) (SA 1 1 0 1) (SA 2 1 0 1) initB11 blk11.1 blk11.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl16 _, fl17 _⟩
private abbrev block12_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1 1) A27AMod56.Q56.fullLo_9 A27AMod56.Q56.fullHi_9 := by
  have hp0 : tPair G M96 (sgn 0 0 1 1) A27AMod56.Q56.fullLo_9 A27AMod56.Q56.fullHi_9 := by
    have hs := A27AMod56.Q56.tpair_9 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 8 ∣ 56) (by decide : 8 ∣ 72) (A27AMod56.Q56.sgn 0 1 1 0) (sgn 0 0 1 1) (fun r => ([0, 1, 0, 1, 0, -1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block13_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1 1) (blkL blk13.1 0) (blkH blk13.1 0) ∧ tPair G M96 (sgn 2 0 1 1) (blkL blk13.1 1) (blkH blk13.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB13 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.2 := by
    intro M hM
    dsimp only [initB13, initB13Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1 1) P19 N19 _ (fl19 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1 1) P20 N20 _ (fl20 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1 1) (sgn 2 0 1 1) (SA 1 0 1 1) (SA 2 0 1 1) initB13 blk13.1 blk13.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl19 _, fl20 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block14_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1 1) (blkL blk14.1 0) (blkH blk14.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB14 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1 := by
    intro M hM
    dsimp only [initB14, initB14Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1 1) P21 N21 _ (fl21 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1 1) (SA 0 1 1 1) initB14 blk14.1 blk14.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl21 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block15_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1 1) (blkL blk15.1 0) (blkH blk15.1 0) ∧ tPair G M96 (sgn 2 1 1 1) (blkL blk15.1 1) (blkH blk15.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB15 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2 := by
    intro M hM
    dsimp only [initB15, initB15Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1 1) P22 N22 _ (fl22 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1 1) P23 N23 _ (fl23 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1 1) (sgn 2 1 1 1) (SA 1 1 1 1) (SA 2 1 1 1) initB15 blk15.1 blk15.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl22 _, fl23 _⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 72) (hc : a.Coprime 72) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q72 lastLoV_q72))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q72 lastHiV_q72))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 72 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 72 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 72 a x - (x : ℝ) / ((72 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 24 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (72 : ℕ).totient = 24 := by decide
  have habs : ∀ k < nodes, |((72 : ℕ).totient : ℤ) * shortLoGen 72 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((72 : ℕ).totient : ℤ) * shortHiGen 72 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 72 24 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((72 : ℕ).totient : ℤ) * shortLoGen 72 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 24 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((72 : ℕ).totient : ℤ) * shortHiGen 72 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 24 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((72 : ℕ).totient : ℤ) * shortLoGen 72 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((72 : ℕ).totient : ℤ) * shortHiGen 72 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 1 72 45 9 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 72 B0 logBin a (4 * (start + k))) (shortHiGen 72 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 72 : ℝ) * A27AIntegerNode.psi 72 a (nodeX k)) := fun k hk => by
    have hs := sound17 (q := 72) (E := 45) (E0 := 9) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox17_eq 72 B0 a _).1, (shortBox17_eq 72 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q72
  exact interval_of_allLe_bound (s := 1) (shMul := 1) (q := 72) (E := 45) (E0 := 9) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q72 {a x : ℕ} (ha : a < 72) (hc : a.Coprime 72) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 72 a x - (x : ℝ) / ((72 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 72 a x - (x : ℝ) / ((72 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2⟩ := block1_sound hM96
  have hb3 := block2_sound hM96
  obtain ⟨hb4, hb5⟩ := block3_sound hM96
  have hb6 := block4_sound hM96
  obtain ⟨hb7, hb8⟩ := block5_sound hM96
  have hb9 := block6_sound hM96
  obtain ⟨hb10, hb11⟩ := block7_sound hM96
  have hb12 := block8_sound hM96
  obtain ⟨hb13, hb14⟩ := block9_sound hM96
  have hb15 := block10_sound hM96
  obtain ⟨hb16, hb17⟩ := block11_sound hM96
  have hb18 := block12_sound hM96
  obtain ⟨hb19, hb20⟩ := block13_sound hM96
  have hb21 := block14_sound hM96
  obtain ⟨hb22, hb23⟩ := block15_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 : ℕ),
      tPair G M96 (sgn 0 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0 0) l1 h1 → tPair G M96 (sgn 2 0 0 0) l2 h2 → tPair G M96 (sgn 0 1 0 0) l3 h3 → tPair G M96 (sgn 1 1 0 0) l4 h4 → tPair G M96 (sgn 2 1 0 0) l5 h5 → tPair G M96 (sgn 0 0 1 0) l6 h6 → tPair G M96 (sgn 1 0 1 0) l7 h7 → tPair G M96 (sgn 2 0 1 0) l8 h8 → tPair G M96 (sgn 0 1 1 0) l9 h9 → tPair G M96 (sgn 1 1 1 0) l10 h10 → tPair G M96 (sgn 2 1 1 0) l11 h11 → tPair G M96 (sgn 0 0 0 1) l12 h12 → tPair G M96 (sgn 1 0 0 1) l13 h13 → tPair G M96 (sgn 2 0 0 1) l14 h14 → tPair G M96 (sgn 0 1 0 1) l15 h15 → tPair G M96 (sgn 1 1 0 1) l16 h16 → tPair G M96 (sgn 2 1 0 1) l17 h17 → tPair G M96 (sgn 0 0 1 1) l18 h18 → tPair G M96 (sgn 1 0 1 1) l19 h19 → tPair G M96 (sgn 2 0 1 1) l20 h20 → tPair G M96 (sgn 0 1 1 1) l21 h21 → tPair G M96 (sgn 1 1 1 1) l22 h22 → tPair G M96 (sgn 2 1 1 1) l23 h23 →
      checkAll (buildLinTabS loLineW_q72 lastLoV_q72) (buildLinTabS hiLineW_q72 lastHiV_q72) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ = true →
      |A27AIntegerNode.psi 72 a x - (x : ℝ) / ((72 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 72 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 72 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ hM96 ha hc hx10 hx11 linSpec_q72.1 linSpec_q72.2.1 rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm)))) (Prod.ext ((a3.1.trans (fl3 uL).symm)) (QuadraticAlgebra.ext ((a4.1.trans (fl4 uL).symm)) ((a5.1.trans (fl5 uL).symm))))) (Prod.ext (Prod.ext ((a6.1.trans (fl6 uL).symm)) (QuadraticAlgebra.ext ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)))) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm)))))) (Prod.ext (Prod.ext (Prod.ext ((a12.1.trans (fl12 uL).symm)) (QuadraticAlgebra.ext ((a13.1.trans (fl13 uL).symm)) ((a14.1.trans (fl14 uL).symm)))) (Prod.ext ((a15.1.trans (fl15 uL).symm)) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm))))) (Prod.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (QuadraticAlgebra.ext ((a19.1.trans (fl19 uL).symm)) ((a20.1.trans (fl20 uL).symm)))) (Prod.ext ((a21.1.trans (fl21 uL).symm)) (QuadraticAlgebra.ext ((a22.1.trans (fl22 uL).symm)) ((a23.1.trans (fl23 uL).symm))))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm)))) (Prod.ext ((a3.2.trans (fl3 uH).symm)) (QuadraticAlgebra.ext ((a4.2.trans (fl4 uH).symm)) ((a5.2.trans (fl5 uH).symm))))) (Prod.ext (Prod.ext ((a6.2.trans (fl6 uH).symm)) (QuadraticAlgebra.ext ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)))) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm)))))) (Prod.ext (Prod.ext (Prod.ext ((a12.2.trans (fl12 uH).symm)) (QuadraticAlgebra.ext ((a13.2.trans (fl13 uH).symm)) ((a14.2.trans (fl14 uH).symm)))) (Prod.ext ((a15.2.trans (fl15 uH).symm)) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm))))) (Prod.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (QuadraticAlgebra.ext ((a19.2.trans (fl19 uH).symm)) ((a20.2.trans (fl20 uH).symm)))) (Prod.ext ((a21.2.trans (fl21 uH).symm)) (QuadraticAlgebra.ext ((a22.2.trans (fl22 uH).symm)) ((a23.2.trans (fl23 uH).symm))))))) hchk
  exact hwrap A27AMod56.Q56.fullLo_0 (blkL blk1.1 0) (blkL blk1.1 1) (blkL blk2.1 0) (blkL blk3.1 0) (blkL blk3.1 1) A27AMod56.Q56.fullLo_6 (blkL blk5.1 0) (blkL blk5.1 1) (blkL blk6.1 0) (blkL blk7.1 0) (blkL blk7.1 1) A27AMod56.Q56.fullLo_3 (blkL blk9.1 0) (blkL blk9.1 1) (blkL blk10.1 0) (blkL blk11.1 0) (blkL blk11.1 1) A27AMod56.Q56.fullLo_9 (blkL blk13.1 0) (blkL blk13.1 1) (blkL blk14.1 0) (blkL blk15.1 0) (blkL blk15.1 1) A27AMod56.Q56.fullHi_0 (blkH blk1.1 0) (blkH blk1.1 1) (blkH blk2.1 0) (blkH blk3.1 0) (blkH blk3.1 1) A27AMod56.Q56.fullHi_6 (blkH blk5.1 0) (blkH blk5.1 1) (blkH blk6.1 0) (blkH blk7.1 0) (blkH blk7.1 1) A27AMod56.Q56.fullHi_3 (blkH blk9.1 0) (blkH blk9.1 1) (blkH blk10.1 0) (blkH blk11.1 0) (blkH blk11.1 1) A27AMod56.Q56.fullHi_9 (blkH blk13.1 0) (blkH blk13.1 1) (blkH blk14.1 0) (blkH blk15.1 0) (blkH blk15.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hv

end Q72

namespace Q84

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 84
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 84 5 17 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 84 13 13 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 84 17 5 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 84 11 23 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 84 19 31 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 84 23 11 rank5Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 84 92820 [5, 13, 17] 768 302724 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 84) (t : ℝ) :
    A27ADensity.points 84 (2 * A27ALogShort.wheel) a t = A27ADensity.points 84 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 2 ∣ 84)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 84 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (84 : ℕ).totient)) (27 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 84 84 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 84 420 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 84 5460 rank2Q :=
    A27AEndpointRank.extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 84 92820 rank3Q :=
    A27AEndpointRank.extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have hb0 : A27ADensity.ErrorBound 84 92820 ((768 : ℝ) / 92820) ((302724 : ℝ) / 92820) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h3
      (fastScanW_sound (W := 32) (d := 14) (ps := [5, 13, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 92820)
    (by decide : (11 : ℕ).Coprime 84) (by decide +kernel : A27ADensity.Invertible 84 11) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 1021020)
    (by decide : (19 : ℕ).Coprime 84) (by decide +kernel : A27ADensity.Invertible 84 19) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 19399380)
    (by decide : (23 : ℕ).Coprime 84) (by decide +kernel : A27ADensity.Invertible 84 23) hb2
  have hW : 19399380 * 23 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (84 : ℕ).totient = 24 := by decide
  have hrho : ((768 : ℝ) / 92820) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (84 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((302724 : ℝ) / 92820)))) ≤ (27 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 84).all fun a => !decide (a.Coprime 84) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 24) : ℕ) : ℤ) * (rank6Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 8 * (A27ALogShort.wheel * 24))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 84 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (84 : ℕ).totient)) (8 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 84 84 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 84 420 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 84 5460 rank2Q :=
    A27AEndpointRank.extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 84 92820 rank3Q :=
    A27AEndpointRank.extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 84 1021020 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 84 19399380 rank5Q :=
    A27AEndpointRank.extend (p := 19) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 84 446185740 rank6Q :=
    A27AEndpointRank.extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have hW : 446185740 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at h6
  have hrw : A27AEndpointRank.RankCorrect 84 A27ALogShort.wheel rank6Q := fun a ha hc n => by
    have h := h6 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 24)) (E0 := 8) (by decide) hrw ep_ok
  have hphi : (84 : ℕ).totient = 24 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 37, 25, 13, 61, 73, 29, 65, 53, 41, 5, 17, 43, 79, 67, 55, 19, 31, 71, 23, 11, 83, 47, 59]
private def dlList : List ℕ := [0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 20, 0, 3, 0, 0, 0, 11, 0, 16, 0, 0, 0, 19, 0, 2, 0, 0, 0, 6, 0, 17, 0, 0, 0, 0, 0, 1, 0, 0, 0, 9, 0, 12, 0, 0, 0, 22, 0, 0, 0, 0, 0, 8, 0, 15, 0, 0, 0, 23, 0, 4, 0, 0, 0, 7, 0, 14, 0, 0, 0, 18, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 21]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 3 + b % 3) % 3) + 3 * (((a / 3) % 2 + (b / 3) % 2) % 2) + 6 * (((a / 6) % 2 + (b / 6) % 2) % 2) + 12 * ((a / 12 + b / 12) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 3 (cdivP 2 (cdivP 2 (cdivP 2 ((fun _ _ => 0)))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T2 (T3 (S))))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage3 _) (comp (stage2 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S)))))
private def sgn (a0 a1 a2 a3 c : ℕ) : ℤ := e3 a0 (c % 3) * e2 a1 ((c / 3) % 2) * e2 a2 ((c / 6) % 2) * e2 a3 (c / 12)
private theorem sgn_abs (a0 a1 a2 a3 c : ℕ) (h0 : a0 < 3) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (hc : c < 24) :
    |sgn a0 a1 a2 a3 c| ≤ 1 := by
  unfold sgn
  have h0' : |e3 a0 (c % 3)| ≤ 1 := e3_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 3) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 ((c / 6) % 2)| ≤ 1 := e2_abs a2 h2 _ (Nat.mod_lt _ (by decide))
  have h3' : |e2 a3 (c / 12)| ≤ 1 := e2_abs a3 h3 _ (by omega)
  rw [abs_mul, abs_mul, abs_mul]
  have h01 : |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e3 a0 (c % 3))]
  have h01n : 0 ≤ |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h012 : |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| * |e2 a2 ((c / 6) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e2 a2 ((c / 6) % 2))]
  have h012n : 0 ≤ |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| * |e2 a2 ((c / 6) % 2)| := mul_nonneg h01n (abs_nonneg _)
  nlinarith [abs_nonneg (e2 a3 (c / 12))]
private def slotIdx : List ℕ := [48, 58, 55, 51, 65, 69, 56, 66, 62, 59, 49, 52, 60, 70, 67, 63, 53, 57, 68, 54, 50, 71, 61, 64]
private abbrev E_84 (u : ℕ) := { x : ℕ // x = expRowB u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er0 : E_84 48 := by refine ⟨?v, haveI _x : ?v = expRowB (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er1 : E_84 58 := by refine ⟨?v, haveI _x : ?v = expRowB (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er2 : E_84 55 := by refine ⟨?v, haveI _x : ?v = expRowB (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er3 : E_84 51 := by refine ⟨?v, haveI _x : ?v = expRowB (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er4 : E_84 65 := by refine ⟨?v, haveI _x : ?v = expRowB (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er5 : E_84 69 := by refine ⟨?v, haveI _x : ?v = expRowB (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er6 : E_84 56 := by refine ⟨?v, haveI _x : ?v = expRowB (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er7 : E_84 66 := by refine ⟨?v, haveI _x : ?v = expRowB (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er8 : E_84 62 := by refine ⟨?v, haveI _x : ?v = expRowB (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er9 : E_84 59 := by refine ⟨?v, haveI _x : ?v = expRowB (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er10 : E_84 49 := by refine ⟨?v, haveI _x : ?v = expRowB (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er11 : E_84 52 := by refine ⟨?v, haveI _x : ?v = expRowB (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er12 : E_84 60 := by refine ⟨?v, haveI _x : ?v = expRowB (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er13 : E_84 70 := by refine ⟨?v, haveI _x : ?v = expRowB (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er14 : E_84 67 := by refine ⟨?v, haveI _x : ?v = expRowB (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er15 : E_84 63 := by refine ⟨?v, haveI _x : ?v = expRowB (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er16 : E_84 53 := by refine ⟨?v, haveI _x : ?v = expRowB (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er17 : E_84 57 := by refine ⟨?v, haveI _x : ?v = expRowB (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er18 : E_84 68 := by refine ⟨?v, haveI _x : ?v = expRowB (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er19 : E_84 54 := by refine ⟨?v, haveI _x : ?v = expRowB (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er20 : E_84 50 := by refine ⟨?v, haveI _x : ?v = expRowB (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er21 : E_84 71 := by refine ⟨?v, haveI _x : ?v = expRowB (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er22 : E_84 61 := by refine ⟨?v, haveI _x : ?v = expRowB (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er23 : E_84 64 := by refine ⟨?v, haveI _x : ?v = expRowB (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private noncomputable def rowExp : ℕ → ℕ
  | 0 => er0.1
  | 1 => er1.1
  | 2 => er2.1
  | 3 => er3.1
  | 4 => er4.1
  | 5 => er5.1
  | 6 => er6.1
  | 7 => er7.1
  | 8 => er8.1
  | 9 => er9.1
  | 10 => er10.1
  | 11 => er11.1
  | 12 => er12.1
  | 13 => er13.1
  | 14 => er14.1
  | 15 => er15.1
  | 16 => er16.1
  | 17 => er17.1
  | 18 => er18.1
  | 19 => er19.1
  | 20 => er20.1
  | 21 => er21.1
  | 22 => er22.1
  | 23 => er23.1
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 24 → rowExp c = expRowB (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | _ + 24, h => absurd h (by omega)

private structure OutN where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  f8 : ℕ
  f9 : ℕ
  f10 : ℕ
  f11 : ℕ
  f12 : ℕ
  f13 : ℕ
  f14 : ℕ
  f15 : ℕ
  f16 : ℕ
  f17 : ℕ
  f18 : ℕ
  f19 : ℕ
  f20 : ℕ
  f21 : ℕ
  f22 : ℕ
  f23 : ℕ

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  ((((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩), (((x.f3 : ℕ) : ZMod M96), ⟨((x.f4 : ℕ) : ZMod M96), ((x.f5 : ℕ) : ZMod M96)⟩)), ((((x.f6 : ℕ) : ZMod M96), ⟨((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96)⟩), (((x.f9 : ℕ) : ZMod M96), ⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩))), (((((x.f12 : ℕ) : ZMod M96), ⟨((x.f13 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96)⟩), (((x.f15 : ℕ) : ZMod M96), ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩)), ((((x.f18 : ℕ) : ZMod M96), ⟨((x.f19 : ℕ) : ZMod M96), ((x.f20 : ℕ) : ZMod M96)⟩), (((x.f21 : ℕ) : ZMod M96), ⟨((x.f22 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96)⟩))))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 j : ℕ) : ℕ :=
  if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if j = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 3; let j1 := c / 3 % 2; let j2 := c / 6 % 2; let j3 := c / 12
  bindZ ((E2_invOut j1 (E2_invOut j2 (E2_invOut j3 x.f0 x.f12) (E2_invOut j3 x.f6 x.f18)) (E2_invOut j2 (E2_invOut j3 x.f3 x.f15) (E2_invOut j3 x.f9 x.f21)))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 (E2_invOut j3 x.f1 x.f13) (E2_invOut j3 x.f7 x.f19)) (E2_invOut j2 (E2_invOut j3 x.f4 x.f16) (E2_invOut j3 x.f10 x.f22)))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 (E2_invOut j3 x.f2 x.f14) (E2_invOut j3 x.f8 x.f20)) (E2_invOut j2 (E2_invOut j3 x.f5 x.f17) (E2_invOut j3 x.f11 x.f23)))) fun y2 =>
  invInner_invOut y0 y1 y2 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 j : ℕ) (hj : j < 3) :
    ((invInner_invOut y0 y1 y2 j : ℕ) : ZMod M96) = (stage3 (ZMod M96)).inv ((y0 : ZMod M96), ⟨(y1 : ZMod M96), (y2 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage3
  simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 24) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 3 < 3 := Nat.mod_lt c (by decide)
  have hj1 : c / 3 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 6 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdiv2 : c / 3 / 2 = c / 6 := Nat.div_div_eq_div_mul c 3 2
  have hj3 : c / 12 < 2 := by omega
  have hdiv3 : c / 6 / 2 = c / 12 := Nat.div_div_eq_div_mul c 6 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage3 (ZMod M96)).n = 3 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ (c % 3) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2, hdiv3]
  interval_cases (c / 12) <;> interval_cases (c / 6 % 2) <;> interval_cases (c / 3 % 2) <;> (refine Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def P1 : List ℕ := [0,3,6,9,12,15,18,21]
private def N1 : List ℕ := [2,5,8,11,14,17,20,23]
private def P2 : List ℕ := [1,4,7,10,13,16,19,22]
private def N2 : List ℕ := [2,5,8,11,14,17,20,23]
private def P3 : List ℕ := [0,1,2,6,7,8,12,13,14,18,19,20]
private def N3 : List ℕ := [3,4,5,9,10,11,15,16,17,21,22,23]
private def P4 : List ℕ := [0,5,6,11,12,17,18,23]
private def N4 : List ℕ := [2,3,8,9,14,15,20,21]
private def P5 : List ℕ := [1,5,7,11,13,17,19,23]
private def N5 : List ℕ := [2,4,8,10,14,16,20,22]
private def P6 : List ℕ := [0,1,2,3,4,5,12,13,14,15,16,17]
private def N6 : List ℕ := [6,7,8,9,10,11,18,19,20,21,22,23]
private def P7 : List ℕ := [0,3,8,11,12,15,20,23]
private def N7 : List ℕ := [2,5,6,9,14,17,18,21]
private def P8 : List ℕ := [1,4,8,11,13,16,20,23]
private def N8 : List ℕ := [2,5,7,10,14,17,19,22]
private def P9 : List ℕ := [0,1,2,9,10,11,12,13,14,21,22,23]
private def N9 : List ℕ := [3,4,5,6,7,8,15,16,17,18,19,20]
private def P10 : List ℕ := [0,5,8,9,12,17,20,21]
private def N10 : List ℕ := [2,3,6,11,14,15,18,23]
private def P11 : List ℕ := [1,5,8,10,13,17,20,22]
private def N11 : List ℕ := [2,4,7,11,14,16,19,23]
private def P12 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
private def N12 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23]
private def P13 : List ℕ := [0,3,6,9,14,17,20,23]
private def N13 : List ℕ := [2,5,8,11,12,15,18,21]
private def P14 : List ℕ := [1,4,7,10,14,17,20,23]
private def N14 : List ℕ := [2,5,8,11,13,16,19,22]
private def P15 : List ℕ := [0,1,2,6,7,8,15,16,17,21,22,23]
private def N15 : List ℕ := [3,4,5,9,10,11,12,13,14,18,19,20]
private def P16 : List ℕ := [0,5,6,11,14,15,20,21]
private def N16 : List ℕ := [2,3,8,9,12,17,18,23]
private def P17 : List ℕ := [1,5,7,11,14,16,20,22]
private def N17 : List ℕ := [2,4,8,10,13,17,19,23]
private def P18 : List ℕ := [0,1,2,3,4,5,18,19,20,21,22,23]
private def N18 : List ℕ := [6,7,8,9,10,11,12,13,14,15,16,17]
private def P19 : List ℕ := [0,3,8,11,14,17,18,21]
private def N19 : List ℕ := [2,5,6,9,12,15,20,23]
private def P20 : List ℕ := [1,4,8,11,14,17,19,22]
private def N20 : List ℕ := [2,5,7,10,13,16,20,23]
private def P21 : List ℕ := [0,1,2,9,10,11,15,16,17,18,19,20]
private def N21 : List ℕ := [3,4,5,6,7,8,12,13,14,21,22,23]
private def P22 : List ℕ := [0,5,8,9,14,15,18,23]
private def N22 : List ℕ := [2,3,6,11,12,17,20,21]
private def P23 : List ℕ := [1,5,8,10,14,16,19,23]
private def N23 : List ℕ := [2,4,7,11,13,17,20,22]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1.1 = ∑ c ∈ range 24, (sgn 0 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.1.2.re = ∑ c ∈ range 24, (sgn 1 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.1.2.im = ∑ c ∈ range 24, (sgn 2 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.1 = ∑ c ∈ range 24, (sgn 0 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.2.re = ∑ c ∈ range 24, (sgn 1 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.1.2.2.im = ∑ c ∈ range 24, (sgn 2 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.2.1.1 = ∑ c ∈ range 24, (sgn 0 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.2.1.2.re = ∑ c ∈ range 24, (sgn 1 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.2.1.2.im = ∑ c ∈ range 24, (sgn 2 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.2.2.1 = ∑ c ∈ range 24, (sgn 0 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).1.2.2.2.re = ∑ c ∈ range 24, (sgn 1 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).1.2.2.2.im = ∑ c ∈ range 24, (sgn 2 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).2.1.1.1 = ∑ c ∈ range 24, (sgn 0 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 1) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).2.1.1.2.re = ∑ c ∈ range 24, (sgn 1 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 1) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).2.1.1.2.im = ∑ c ∈ range 24, (sgn 2 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 1) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).2.1.2.1 = ∑ c ∈ range 24, (sgn 0 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 1) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).2.1.2.2.re = ∑ c ∈ range 24, (sgn 1 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 1) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).2.1.2.2.im = ∑ c ∈ range 24, (sgn 2 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 1) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).2.2.1.1 = ∑ c ∈ range 24, (sgn 0 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 1) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).2.2.1.2.re = ∑ c ∈ range 24, (sgn 1 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 1) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P19, N19, List.sum_cons]; ring
private theorem fl20 (u : ℕ → S) : (fw u).2.2.1.2.im = ∑ c ∈ range 24, (sgn 2 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 1) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P20, N20, List.sum_cons]; ring
private theorem fl21 (u : ℕ → S) : (fw u).2.2.2.1 = ∑ c ∈ range 24, (sgn 0 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 1) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P21, N21, List.sum_cons]; ring
private theorem fl22 (u : ℕ → S) : (fw u).2.2.2.2.re = ∑ c ∈ range 24, (sgn 1 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P22, N22, List.sum_cons]; ring
private theorem fl23 (u : ℕ → S) : (fw u).2.2.2.2.im = ∑ c ∈ range 24, (sgn 2 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P23, N23, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 24 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P6) (sumL r N6)
private noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8))
private noncomputable def initB5 : (ℕ × ℕ) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk5 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB5) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P9) (sumL r N9)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11))
private noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk7 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB12Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P18) (sumL r N18)
private noncomputable def initB12 : ℕ := initB12Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk12 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB13Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P19) (sumL r N19), sb (24 * len 2) (sumL r P20) (sumL r N20))
private noncomputable def initB13 : (ℕ × ℕ) := initB13Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk13 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB14Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P21) (sumL r N21)
private noncomputable def initB14 : ℕ := initB14Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk14 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB15Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P22) (sumL r N22), sb (24 * len 2) (sumL r P23) (sumL r N23))
private noncomputable def initB15 : (ℕ × ℕ) := initB15Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk15 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) := (by conv => rhs; whnf); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q84 lastLoV_q84) fun loTab =>
  bindZ (buildLinTabS hiLineW_q84 lastHiV_q84) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨A27AMod56.Q56.fullLo_0, A27AMod56.Q56.fullLo_1, A27AMod56.Q56.fullLo_2, A27AMod56.Q56.fullLo_12, A27AMod56.Q56.fullLo_13, A27AMod56.Q56.fullLo_14, (blkL blk4.1 0), (blkL blk5.1 0), (blkL blk5.1 1), (blkL blk6.1 0), (blkL blk7.1 0), (blkL blk7.1 1), A27AMod56.Q56.fullLo_3, A27AMod56.Q56.fullLo_4, A27AMod56.Q56.fullLo_5, A27AMod56.Q56.fullLo_15, A27AMod56.Q56.fullLo_16, A27AMod56.Q56.fullLo_17, (blkL blk12.1 0), (blkL blk13.1 0), (blkL blk13.1 1), (blkL blk14.1 0), (blkL blk15.1 0), (blkL blk15.1 1)⟩ ⟨A27AMod56.Q56.fullHi_0, A27AMod56.Q56.fullHi_1, A27AMod56.Q56.fullHi_2, A27AMod56.Q56.fullHi_12, A27AMod56.Q56.fullHi_13, A27AMod56.Q56.fullHi_14, (blkH blk4.1 0), (blkH blk5.1 0), (blkH blk5.1 1), (blkH blk6.1 0), (blkH blk7.1 0), (blkH blk7.1 1), A27AMod56.Q56.fullHi_3, A27AMod56.Q56.fullHi_4, A27AMod56.Q56.fullHi_5, A27AMod56.Q56.fullHi_15, A27AMod56.Q56.fullHi_16, A27AMod56.Q56.fullHi_17, (blkH blk12.1 0), (blkH blk13.1 0), (blkH blk13.1 1), (blkH blk14.1 0), (blkH blk15.1 0), (blkH blk15.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 84 :=
  mkGroupSpec 24 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 24, res c < 84 := G.res_lt
private theorem dl_spec_all : ∀ r < 84, r.Coprime 84 → dl r < 24 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 a3 : ℕ) (h0 : a0 < 3 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) (h3 : a3 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 a3 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 a3 c h0 h1 h2 h3 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 24) :
    rowExp c = packed 24 n1 (fun i => count 84 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 24 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsB.length ∧ unitSlotsB.getD (slotIdx.getD j 0) 0 = 128 + res j)) = true := by decide
  have hm := (allRange_eq 6 24 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowB_eq_packed (slotIdx.getD c 0) 84 128 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q84 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 24) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 84 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 24, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk



private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 0) A27AMod56.Q56.fullLo_0 A27AMod56.Q56.fullHi_0 := by
  have hp0 : tPair G M96 (sgn 0 0 0 0) A27AMod56.Q56.fullLo_0 A27AMod56.Q56.fullHi_0 := by
    have hs := A27AMod56.Q56.tpair_0 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 0 0 0 0) (sgn 0 0 0 0) (fun r => ([0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block1_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0 0) A27AMod56.Q56.fullLo_1 A27AMod56.Q56.fullHi_1 ∧ tPair G M96 (sgn 2 0 0 0) A27AMod56.Q56.fullLo_2 A27AMod56.Q56.fullHi_2 := by
  have hp0 : tPair G M96 (sgn 1 0 0 0) A27AMod56.Q56.fullLo_1 A27AMod56.Q56.fullHi_1 := by
    have hs := A27AMod56.Q56.tpair_1 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 1 0 0 0) (sgn 1 0 0 0) (fun r => ([0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 2 0 0 0) A27AMod56.Q56.fullLo_2 A27AMod56.Q56.fullHi_2 := by
    have hs := A27AMod56.Q56.tpair_2 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 2 0 0 0) (sgn 2 0 0 0) (fun r => ([0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0 0) A27AMod56.Q56.fullLo_12 A27AMod56.Q56.fullHi_12 := by
  have hp0 : tPair G M96 (sgn 0 1 0 0) A27AMod56.Q56.fullLo_12 A27AMod56.Q56.fullHi_12 := by
    have hs := A27AMod56.Q56.tpair_12 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 0 0 0 1) (sgn 0 1 0 0) (fun r => ([0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0 0) A27AMod56.Q56.fullLo_13 A27AMod56.Q56.fullHi_13 ∧ tPair G M96 (sgn 2 1 0 0) A27AMod56.Q56.fullLo_14 A27AMod56.Q56.fullHi_14 := by
  have hp0 : tPair G M96 (sgn 1 1 0 0) A27AMod56.Q56.fullLo_13 A27AMod56.Q56.fullHi_13 := by
    have hs := A27AMod56.Q56.tpair_13 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 1 0 0 1) (sgn 1 1 0 0) (fun r => ([0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 2 1 0 0) A27AMod56.Q56.fullLo_14 A27AMod56.Q56.fullHi_14 := by
    have hs := A27AMod56.Q56.tpair_14 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 2 0 0 1) (sgn 2 1 0 0) (fun r => ([0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1 0) (blkL blk4.1 0) (blkH blk4.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1 0) P6 N6 _ (fl6 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1 0) (SA 0 0 1 0) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl6 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1 0) (blkL blk5.1 0) (blkH blk5.1 0) ∧ tPair G M96 (sgn 2 0 1 0) (blkL blk5.1 1) (blkH blk5.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1 0) P7 N7 _ (fl7 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1 0) P8 N8 _ (fl8 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1 0) (sgn 2 0 1 0) (SA 1 0 1 0) (SA 2 0 1 0) initB5 blk5.1 blk5.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl7 _, fl8 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1 0) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1 0) P9 N9 _ (fl9 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1 0) (SA 0 1 1 0) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl9 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1 0) (blkL blk7.1 0) (blkH blk7.1 0) ∧ tPair G M96 (sgn 2 1 1 0) (blkL blk7.1 1) (blkH blk7.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1 0) P10 N10 _ (fl10 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1 0) P11 N11 _ (fl11 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1 0) (sgn 2 1 1 0) (SA 1 1 1 0) (SA 2 1 1 0) initB7 blk7.1 blk7.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl10 _, fl11 _⟩
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 1) A27AMod56.Q56.fullLo_3 A27AMod56.Q56.fullHi_3 := by
  have hp0 : tPair G M96 (sgn 0 0 0 1) A27AMod56.Q56.fullLo_3 A27AMod56.Q56.fullHi_3 := by
    have hs := A27AMod56.Q56.tpair_3 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 0 1 0 0) (sgn 0 0 0 1) (fun r => ([0, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0 1) A27AMod56.Q56.fullLo_4 A27AMod56.Q56.fullHi_4 ∧ tPair G M96 (sgn 2 0 0 1) A27AMod56.Q56.fullLo_5 A27AMod56.Q56.fullHi_5 := by
  have hp0 : tPair G M96 (sgn 1 0 0 1) A27AMod56.Q56.fullLo_4 A27AMod56.Q56.fullHi_4 := by
    have hs := A27AMod56.Q56.tpair_4 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 1 1 0 0) (sgn 1 0 0 1) (fun r => ([0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 2 0 0 1) A27AMod56.Q56.fullLo_5 A27AMod56.Q56.fullHi_5 := by
    have hs := A27AMod56.Q56.tpair_5 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 2 1 0 0) (sgn 2 0 0 1) (fun r => ([0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0 1) A27AMod56.Q56.fullLo_15 A27AMod56.Q56.fullHi_15 := by
  have hp0 : tPair G M96 (sgn 0 1 0 1) A27AMod56.Q56.fullLo_15 A27AMod56.Q56.fullHi_15 := by
    have hs := A27AMod56.Q56.tpair_15 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 0 1 0 1) (sgn 0 1 0 1) (fun r => ([0, 1, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0 1) A27AMod56.Q56.fullLo_16 A27AMod56.Q56.fullHi_16 ∧ tPair G M96 (sgn 2 1 0 1) A27AMod56.Q56.fullLo_17 A27AMod56.Q56.fullHi_17 := by
  have hp0 : tPair G M96 (sgn 1 1 0 1) A27AMod56.Q56.fullLo_16 A27AMod56.Q56.fullHi_16 := by
    have hs := A27AMod56.Q56.tpair_16 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 1 1 0 1) (sgn 1 1 0 1) (fun r => ([0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 2 1 0 1) A27AMod56.Q56.fullLo_17 A27AMod56.Q56.fullHi_17 := by
    have hs := A27AMod56.Q56.tpair_17 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod56.Q56.G G (by decide) (by decide) (by decide : 28 ∣ 56) (by decide : 28 ∣ 84) (A27AMod56.Q56.sgn 2 1 0 1) (sgn 2 1 0 1) (fun r => ([0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block12_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1 1) (blkL blk12.1 0) (blkH blk12.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB12 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.1 := by
    intro M hM
    dsimp only [initB12, initB12Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1 1) P18 N18 _ (fl18 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1 1) (SA 0 0 1 1) initB12 blk12.1 blk12.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl18 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block13_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1 1) (blkL blk13.1 0) (blkH blk13.1 0) ∧ tPair G M96 (sgn 2 0 1 1) (blkL blk13.1 1) (blkH blk13.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB13 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1.2 := by
    intro M hM
    dsimp only [initB13, initB13Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1 1) P19 N19 _ (fl19 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1 1) P20 N20 _ (fl20 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 0 1 1) (sgn 2 0 1 1) (SA 1 0 1 1) (SA 2 0 1 1) initB13 blk13.1 blk13.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl19 _, fl20 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block14_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1 1) (blkL blk14.1 0) (blkH blk14.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB14 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1 := by
    intro M hM
    dsimp only [initB14, initB14Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1 1) P21 N21 _ (fl21 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1 1) (SA 0 1 1 1) initB14 blk14.1 blk14.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl21 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block15_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1 1) (blkL blk15.1 0) (blkH blk15.1 0) ∧ tPair G M96 (sgn 2 1 1 1) (blkL blk15.1 1) (blkH blk15.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB15 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2 := by
    intro M hM
    dsimp only [initB15, initB15Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1 1) P22 N22 _ (fl22 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1 1) P23 N23 _ (fl23 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qw G hM96 (sgn 1 1 1 1) (sgn 2 1 1 1) (SA 1 1 1 1) (SA 2 1 1 1) initB15 blk15.1 blk15.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl22 _, fl23 _⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 84) (hc : a.Coprime 84) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q84 lastLoV_q84))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q84 lastHiV_q84))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 84 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 84 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 84 a x - (x : ℝ) / ((84 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 24 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (84 : ℕ).totient = 24 := by decide
  have habs : ∀ k < nodes, |((84 : ℕ).totient : ℤ) * shortLoGen 84 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((84 : ℕ).totient : ℤ) * shortHiGen 84 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 84 24 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((84 : ℕ).totient : ℤ) * shortLoGen 84 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 24 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((84 : ℕ).totient : ℤ) * shortHiGen 84 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 24 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((84 : ℕ).totient : ℤ) * shortLoGen 84 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((84 : ℕ).totient : ℤ) * shortHiGen 84 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 1 84 27 8 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 84 B0 logBin a (4 * (start + k))) (shortHiGen 84 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 84 : ℝ) * A27AIntegerNode.psi 84 a (nodeX k)) := fun k hk => by
    have hs := sound17 (q := 84) (E := 27) (E0 := 8) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox17_eq 84 B0 a _).1, (shortBox17_eq 84 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q84
  exact interval_of_allLe_bound (s := 1) (shMul := 1) (q := 84) (E := 27) (E0 := 8) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q84 {a x : ℕ} (ha : a < 84) (hc : a.Coprime 84) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 84 a x - (x : ℝ) / ((84 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 84 a x - (x : ℝ) / ((84 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2⟩ := block1_sound hM96
  have hb3 := block2_sound hM96
  obtain ⟨hb4, hb5⟩ := block3_sound hM96
  have hb6 := block4_sound hM96
  obtain ⟨hb7, hb8⟩ := block5_sound hM96
  have hb9 := block6_sound hM96
  obtain ⟨hb10, hb11⟩ := block7_sound hM96
  have hb12 := block8_sound hM96
  obtain ⟨hb13, hb14⟩ := block9_sound hM96
  have hb15 := block10_sound hM96
  obtain ⟨hb16, hb17⟩ := block11_sound hM96
  have hb18 := block12_sound hM96
  obtain ⟨hb19, hb20⟩ := block13_sound hM96
  have hb21 := block14_sound hM96
  obtain ⟨hb22, hb23⟩ := block15_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 : ℕ),
      tPair G M96 (sgn 0 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0 0) l1 h1 → tPair G M96 (sgn 2 0 0 0) l2 h2 → tPair G M96 (sgn 0 1 0 0) l3 h3 → tPair G M96 (sgn 1 1 0 0) l4 h4 → tPair G M96 (sgn 2 1 0 0) l5 h5 → tPair G M96 (sgn 0 0 1 0) l6 h6 → tPair G M96 (sgn 1 0 1 0) l7 h7 → tPair G M96 (sgn 2 0 1 0) l8 h8 → tPair G M96 (sgn 0 1 1 0) l9 h9 → tPair G M96 (sgn 1 1 1 0) l10 h10 → tPair G M96 (sgn 2 1 1 0) l11 h11 → tPair G M96 (sgn 0 0 0 1) l12 h12 → tPair G M96 (sgn 1 0 0 1) l13 h13 → tPair G M96 (sgn 2 0 0 1) l14 h14 → tPair G M96 (sgn 0 1 0 1) l15 h15 → tPair G M96 (sgn 1 1 0 1) l16 h16 → tPair G M96 (sgn 2 1 0 1) l17 h17 → tPair G M96 (sgn 0 0 1 1) l18 h18 → tPair G M96 (sgn 1 0 1 1) l19 h19 → tPair G M96 (sgn 2 0 1 1) l20 h20 → tPair G M96 (sgn 0 1 1 1) l21 h21 → tPair G M96 (sgn 1 1 1 1) l22 h22 → tPair G M96 (sgn 2 1 1 1) l23 h23 →
      checkAll (buildLinTabS loLineW_q84 lastLoV_q84) (buildLinTabS hiLineW_q84 lastHiV_q84) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ = true →
      |A27AIntegerNode.psi 84 a x - (x : ℝ) / ((84 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 84 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 84 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ hM96 ha hc hx10 hx11 linSpec_q84.1 linSpec_q84.2.1 rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm)))) (Prod.ext ((a3.1.trans (fl3 uL).symm)) (QuadraticAlgebra.ext ((a4.1.trans (fl4 uL).symm)) ((a5.1.trans (fl5 uL).symm))))) (Prod.ext (Prod.ext ((a6.1.trans (fl6 uL).symm)) (QuadraticAlgebra.ext ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)))) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm)))))) (Prod.ext (Prod.ext (Prod.ext ((a12.1.trans (fl12 uL).symm)) (QuadraticAlgebra.ext ((a13.1.trans (fl13 uL).symm)) ((a14.1.trans (fl14 uL).symm)))) (Prod.ext ((a15.1.trans (fl15 uL).symm)) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm))))) (Prod.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (QuadraticAlgebra.ext ((a19.1.trans (fl19 uL).symm)) ((a20.1.trans (fl20 uL).symm)))) (Prod.ext ((a21.1.trans (fl21 uL).symm)) (QuadraticAlgebra.ext ((a22.1.trans (fl22 uL).symm)) ((a23.1.trans (fl23 uL).symm))))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm)))) (Prod.ext ((a3.2.trans (fl3 uH).symm)) (QuadraticAlgebra.ext ((a4.2.trans (fl4 uH).symm)) ((a5.2.trans (fl5 uH).symm))))) (Prod.ext (Prod.ext ((a6.2.trans (fl6 uH).symm)) (QuadraticAlgebra.ext ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)))) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm)))))) (Prod.ext (Prod.ext (Prod.ext ((a12.2.trans (fl12 uH).symm)) (QuadraticAlgebra.ext ((a13.2.trans (fl13 uH).symm)) ((a14.2.trans (fl14 uH).symm)))) (Prod.ext ((a15.2.trans (fl15 uH).symm)) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm))))) (Prod.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (QuadraticAlgebra.ext ((a19.2.trans (fl19 uH).symm)) ((a20.2.trans (fl20 uH).symm)))) (Prod.ext ((a21.2.trans (fl21 uH).symm)) (QuadraticAlgebra.ext ((a22.2.trans (fl22 uH).symm)) ((a23.2.trans (fl23 uH).symm))))))) hchk
  exact hwrap A27AMod56.Q56.fullLo_0 A27AMod56.Q56.fullLo_1 A27AMod56.Q56.fullLo_2 A27AMod56.Q56.fullLo_12 A27AMod56.Q56.fullLo_13 A27AMod56.Q56.fullLo_14 (blkL blk4.1 0) (blkL blk5.1 0) (blkL blk5.1 1) (blkL blk6.1 0) (blkL blk7.1 0) (blkL blk7.1 1) A27AMod56.Q56.fullLo_3 A27AMod56.Q56.fullLo_4 A27AMod56.Q56.fullLo_5 A27AMod56.Q56.fullLo_15 A27AMod56.Q56.fullLo_16 A27AMod56.Q56.fullLo_17 (blkL blk12.1 0) (blkL blk13.1 0) (blkL blk13.1 1) (blkL blk14.1 0) (blkL blk15.1 0) (blkL blk15.1 1) A27AMod56.Q56.fullHi_0 A27AMod56.Q56.fullHi_1 A27AMod56.Q56.fullHi_2 A27AMod56.Q56.fullHi_12 A27AMod56.Q56.fullHi_13 A27AMod56.Q56.fullHi_14 (blkH blk4.1 0) (blkH blk5.1 0) (blkH blk5.1 1) (blkH blk6.1 0) (blkH blk7.1 0) (blkH blk7.1 1) A27AMod56.Q56.fullHi_3 A27AMod56.Q56.fullHi_4 A27AMod56.Q56.fullHi_5 A27AMod56.Q56.fullHi_15 A27AMod56.Q56.fullHi_16 A27AMod56.Q56.fullHi_17 (blkH blk12.1 0) (blkH blk13.1 0) (blkH blk13.1 1) (blkH blk14.1 0) (blkH blk15.1 0) (blkH blk15.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hv

end Q84

theorem bound_q72 {a x : ℕ} (ha : a < 72) (hc : a.Coprime 72) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 72 a x - (x : ℝ) / ((72 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q72.bound_q72 ha hc hx10 hx11

theorem bound_q84 {a x : ℕ} (ha : a < 84) (hc : a.Coprime 84) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 84 a x - (x : ℝ) / ((84 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q84.bound_q84 ha hc hx10 hx11

end
end A27AMod7284
