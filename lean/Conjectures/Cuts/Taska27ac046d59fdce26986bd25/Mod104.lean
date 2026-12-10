import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Banks
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod100
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D02

namespace A27AMod104
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale16Edges A27AModCommon A27AHist16

noncomputable section
deriving instance DecidableEq for LeafWin
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q104 : ℕ := A27AModData.loLineW_q104
private def hiLineW_q104 : ℕ := A27AModData.hiLineW_q104
private def lastLoV_q104 : ℕ := 77371248584995206811119486
private def lastHiV_q104 : ℕ := 77371248587800932951014024

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkLast_ok : chkLastS 1 1 36 8 48 regW39 lastLoV_q104 lastHiV_q104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 36 8 48 regW39 loLineW_q104 hiLineW_q104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 36 8 48 regW39 loLineW_q104 hiLineW_q104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 36 8 48 regW39 loLineW_q104 hiLineW_q104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 36 8 48 regW39 loLineW_q104 hiLineW_q104 = true := by decide +kernel

private theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 36 8 48 regW39 loLineW_q104 hiLineW_q104 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q104 : LinSpec 104 36 8 loLineW_q104 hiLineW_q104 lastLoV_q104 lastHiV_q104 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 104) (qMulV := 1) (cMulV := 1) (E := 36) (E0 := 8) (phi := 48)
    (regW := regW39) (loLineW := loLineW_q104) (hiLineW := hiLineW_q104) (lastLoV := lastLoV_q104) (lastHiV := lastHiV_q104)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

namespace Q104

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 104
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 3 35 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 5 21 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 7 15 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 11 19 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 17 49 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 19 11 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 104 23 95 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 104 120120 [3, 5, 7, 11] 480 533640 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 104) (t : ℝ) :
    A27ADensity.points 104 (4 * A27ALogShort.wheel) a t = A27ADensity.points 104 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 4 ∣ 104)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 104 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (104 : ℕ).totient)) (36 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 104 104 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 104 312 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 104 1560 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 104 10920 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 104 120120 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : A27ADensity.ErrorBound 104 120120 ((480 : ℝ) / 120120) ((533640 : ℝ) / 120120) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [3, 5, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 120120)
    (by decide : (17 : ℕ).Coprime 104) (by decide +kernel : A27ADensity.Invertible 104 17) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 2042040)
    (by decide : (19 : ℕ).Coprime 104) (by decide +kernel : A27ADensity.Invertible 104 19) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 38798760)
    (by decide : (23 : ℕ).Coprime 104) (by decide +kernel : A27ADensity.Invertible 104 23) hb2
  have hW : 38798760 * 23 = 4 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (104 : ℕ).totient = 48 := by decide
  have hrho : ((480 : ℝ) / 120120) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (104 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((533640 : ℝ) / 120120)))) ≤ (36 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 104).all fun a => !decide (a.Coprime 104) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 48) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 8 * (A27ALogShort.wheel * 48))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 104 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (104 : ℕ).totient)) (8 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 104 104 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 104 312 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 104 1560 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 104 10920 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 104 120120 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 104 2042040 rank5Q :=
    A27AEndpointRank.extend (p := 17) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 104 38798760 rank6Q :=
    A27AEndpointRank.extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 104 892371480 rank7Q :=
    A27AEndpointRank.extend (p := 23) (z := 95) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 892371480 = 4 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 104 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 48)) (E0 := 8) (by decide) hrw ep_ok
  have hphi : (104 : ℕ).totient = 48 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 81, 9, 73, 89, 33, 25, 49, 17, 57, 41, 97, 53, 29, 61, 21, 37, 85, 77, 101, 69, 5, 93, 45, 79, 55, 87, 47, 63, 7, 103, 23, 95, 31, 15, 71, 27, 3, 35, 99, 11, 59, 51, 75, 43, 83, 67, 19]
private def dlList : List ℕ := [0, 0, 0, 37, 0, 21, 0, 29, 0, 2, 0, 40, 0, 0, 0, 34, 0, 8, 0, 47, 0, 15, 0, 31, 0, 6, 0, 36, 0, 13, 0, 33, 0, 5, 0, 38, 0, 16, 0, 0, 0, 10, 0, 44, 0, 23, 0, 27, 0, 7, 0, 42, 0, 12, 0, 25, 0, 9, 0, 41, 0, 14, 0, 28, 0, 0, 0, 46, 0, 20, 0, 35, 0, 3, 0, 43, 0, 18, 0, 24, 0, 1, 0, 45, 0, 17, 0, 26, 0, 4, 0, 0, 0, 22, 0, 32, 0, 11, 0, 39, 0, 19, 0, 30]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 3 + b % 3) % 3) + 3 * (((a / 3) % 4 + (b / 3) % 4) % 4) + 12 * (((a / 12) % 2 + (b / 12) % 2) % 2) + 24 * ((a / 24 + b / 24) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 3 (cdivP 4 (cdivP 2 (cdivP 2 ((fun _ _ => 0)))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T4 (T3 (S))))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage3 _) (comp (stage4 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S)))))
private def sgn (a0 a1 a2 a3 c : ℕ) : ℤ := e3 a0 (c % 3) * e4 a1 ((c / 3) % 4) * e2 a2 ((c / 12) % 2) * e2 a3 (c / 24)
private theorem sgn_abs (a0 a1 a2 a3 c : ℕ) (h0 : a0 < 3) (h1 : a1 < 4) (h2 : a2 < 2) (h3 : a3 < 2) (hc : c < 48) :
    |sgn a0 a1 a2 a3 c| ≤ 1 := by
  unfold sgn
  have h0' : |e3 a0 (c % 3)| ≤ 1 := e3_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e4 a1 ((c / 3) % 4)| ≤ 1 := e4_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 ((c / 12) % 2)| ≤ 1 := e2_abs a2 h2 _ (Nat.mod_lt _ (by decide))
  have h3' : |e2 a3 (c / 24)| ≤ 1 := e2_abs a3 h3 _ (by omega)
  rw [abs_mul, abs_mul, abs_mul]
  have h01 : |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| ≤ 1 := by nlinarith [abs_nonneg (e3 a0 (c % 3))]
  have h01n : 0 ≤ |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h012 : |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| * |e2 a2 ((c / 12) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e2 a2 ((c / 12) % 2))]
  have h012n : 0 ≤ |e3 a0 (c % 3)| * |e4 a1 ((c / 3) % 4)| * |e2 a2 ((c / 12) % 2)| := mul_nonneg h01n (abs_nonneg _)
  nlinarith [abs_nonneg (e2 a3 (c / 24))]
private def slotIdx : List ℕ := [40, 77, 44, 73, 81, 55, 51, 62, 47, 66, 58, 84, 64, 53, 68, 49, 57, 79, 75, 86, 71, 42, 82, 60, 76, 65, 80, 61, 69, 43, 87, 50, 83, 54, 46, 72, 52, 41, 56, 85, 45, 67, 63, 74, 59, 78, 70, 48]
private abbrev E_104 (u : ℕ) := { x : ℕ // x = expRowB u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er0 : E_104 40 := by refine ⟨?v, haveI _x : ?v = expRowB (40) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er1 : E_104 77 := by refine ⟨?v, haveI _x : ?v = expRowB (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er2 : E_104 44 := by refine ⟨?v, haveI _x : ?v = expRowB (44) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er3 : E_104 73 := by refine ⟨?v, haveI _x : ?v = expRowB (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er4 : E_104 81 := by refine ⟨?v, haveI _x : ?v = expRowB (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er5 : E_104 55 := by refine ⟨?v, haveI _x : ?v = expRowB (55) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er6 : E_104 51 := by refine ⟨?v, haveI _x : ?v = expRowB (51) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er7 : E_104 62 := by refine ⟨?v, haveI _x : ?v = expRowB (62) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er8 : E_104 47 := by refine ⟨?v, haveI _x : ?v = expRowB (47) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er9 : E_104 66 := by refine ⟨?v, haveI _x : ?v = expRowB (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er10 : E_104 58 := by refine ⟨?v, haveI _x : ?v = expRowB (58) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er11 : E_104 84 := by refine ⟨?v, haveI _x : ?v = expRowB (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er12 : E_104 64 := by refine ⟨?v, haveI _x : ?v = expRowB (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er13 : E_104 53 := by refine ⟨?v, haveI _x : ?v = expRowB (53) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er14 : E_104 68 := by refine ⟨?v, haveI _x : ?v = expRowB (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er15 : E_104 49 := by refine ⟨?v, haveI _x : ?v = expRowB (49) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er16 : E_104 57 := by refine ⟨?v, haveI _x : ?v = expRowB (57) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er17 : E_104 79 := by refine ⟨?v, haveI _x : ?v = expRowB (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er18 : E_104 75 := by refine ⟨?v, haveI _x : ?v = expRowB (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er19 : E_104 86 := by refine ⟨?v, haveI _x : ?v = expRowB (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er20 : E_104 71 := by refine ⟨?v, haveI _x : ?v = expRowB (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er21 : E_104 42 := by refine ⟨?v, haveI _x : ?v = expRowB (42) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er22 : E_104 82 := by refine ⟨?v, haveI _x : ?v = expRowB (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er23 : E_104 60 := by refine ⟨?v, haveI _x : ?v = expRowB (60) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er24 : E_104 76 := by refine ⟨?v, haveI _x : ?v = expRowB (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er25 : E_104 65 := by refine ⟨?v, haveI _x : ?v = expRowB (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er26 : E_104 80 := by refine ⟨?v, haveI _x : ?v = expRowB (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er27 : E_104 61 := by refine ⟨?v, haveI _x : ?v = expRowB (61) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er28 : E_104 69 := by refine ⟨?v, haveI _x : ?v = expRowB (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er29 : E_104 43 := by refine ⟨?v, haveI _x : ?v = expRowB (43) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er30 : E_104 87 := by refine ⟨?v, haveI _x : ?v = expRowB (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er31 : E_104 50 := by refine ⟨?v, haveI _x : ?v = expRowB (50) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er32 : E_104 83 := by refine ⟨?v, haveI _x : ?v = expRowB (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er33 : E_104 54 := by refine ⟨?v, haveI _x : ?v = expRowB (54) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er34 : E_104 46 := by refine ⟨?v, haveI _x : ?v = expRowB (46) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er35 : E_104 72 := by refine ⟨?v, haveI _x : ?v = expRowB (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er36 : E_104 52 := by refine ⟨?v, haveI _x : ?v = expRowB (52) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er37 : E_104 41 := by refine ⟨?v, haveI _x : ?v = expRowB (41) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er38 : E_104 56 := by refine ⟨?v, haveI _x : ?v = expRowB (56) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er39 : E_104 85 := by refine ⟨?v, haveI _x : ?v = expRowB (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er40 : E_104 45 := by refine ⟨?v, haveI _x : ?v = expRowB (45) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er41 : E_104 67 := by refine ⟨?v, haveI _x : ?v = expRowB (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er42 : E_104 63 := by refine ⟨?v, haveI _x : ?v = expRowB (63) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er43 : E_104 74 := by refine ⟨?v, haveI _x : ?v = expRowB (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er44 : E_104 59 := by refine ⟨?v, haveI _x : ?v = expRowB (59) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er45 : E_104 78 := by refine ⟨?v, haveI _x : ?v = expRowB (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er46 : E_104 70 := by refine ⟨?v, haveI _x : ?v = expRowB (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er47 : E_104 48 := by refine ⟨?v, haveI _x : ?v = expRowB (48) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | 24 => er24.1
  | 25 => er25.1
  | 26 => er26.1
  | 27 => er27.1
  | 28 => er28.1
  | 29 => er29.1
  | 30 => er30.1
  | 31 => er31.1
  | 32 => er32.1
  | 33 => er33.1
  | 34 => er34.1
  | 35 => er35.1
  | 36 => er36.1
  | 37 => er37.1
  | 38 => er38.1
  | 39 => er39.1
  | 40 => er40.1
  | 41 => er41.1
  | 42 => er42.1
  | 43 => er43.1
  | 44 => er44.1
  | 45 => er45.1
  | 46 => er46.1
  | 47 => er47.1
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 48 → rowExp c = expRowB (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | 44, _ => er44.2 | 45, _ => er45.2 | 46, _ => er46.2 | 47, _ => er47.2 | _ + 48, h => absurd h (by omega)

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
  f24 : ℕ
  f25 : ℕ
  f26 : ℕ
  f27 : ℕ
  f28 : ℕ
  f29 : ℕ
  f30 : ℕ
  f31 : ℕ
  f32 : ℕ
  f33 : ℕ
  f34 : ℕ
  f35 : ℕ
  f36 : ℕ
  f37 : ℕ
  f38 : ℕ
  f39 : ℕ
  f40 : ℕ
  f41 : ℕ
  f42 : ℕ
  f43 : ℕ
  f44 : ℕ
  f45 : ℕ
  f46 : ℕ
  f47 : ℕ

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  ((((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩), ((((x.f3 : ℕ) : ZMod M96), ⟨((x.f4 : ℕ) : ZMod M96), ((x.f5 : ℕ) : ZMod M96)⟩), ⟨(((x.f6 : ℕ) : ZMod M96), ⟨((x.f8 : ℕ) : ZMod M96), ((x.f9 : ℕ) : ZMod M96)⟩), (((x.f7 : ℕ) : ZMod M96), ⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩)⟩)), ((((x.f12 : ℕ) : ZMod M96), ⟨((x.f13 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96)⟩), ((((x.f15 : ℕ) : ZMod M96), ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩), ⟨(((x.f18 : ℕ) : ZMod M96), ⟨((x.f20 : ℕ) : ZMod M96), ((x.f21 : ℕ) : ZMod M96)⟩), (((x.f19 : ℕ) : ZMod M96), ⟨((x.f22 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96)⟩)⟩))), (((((x.f24 : ℕ) : ZMod M96), ⟨((x.f25 : ℕ) : ZMod M96), ((x.f26 : ℕ) : ZMod M96)⟩), ((((x.f27 : ℕ) : ZMod M96), ⟨((x.f28 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96)⟩), ⟨(((x.f30 : ℕ) : ZMod M96), ⟨((x.f32 : ℕ) : ZMod M96), ((x.f33 : ℕ) : ZMod M96)⟩), (((x.f31 : ℕ) : ZMod M96), ⟨((x.f34 : ℕ) : ZMod M96), ((x.f35 : ℕ) : ZMod M96)⟩)⟩)), ((((x.f36 : ℕ) : ZMod M96), ⟨((x.f37 : ℕ) : ZMod M96), ((x.f38 : ℕ) : ZMod M96)⟩), ((((x.f39 : ℕ) : ZMod M96), ⟨((x.f40 : ℕ) : ZMod M96), ((x.f41 : ℕ) : ZMod M96)⟩), ⟨(((x.f42 : ℕ) : ZMod M96), ⟨((x.f44 : ℕ) : ZMod M96), ((x.f45 : ℕ) : ZMod M96)⟩), (((x.f43 : ℕ) : ZMod M96), ⟨((x.f46 : ℕ) : ZMod M96), ((x.f47 : ℕ) : ZMod M96)⟩)⟩))))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 j : ℕ) : ℕ :=
  if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if j = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 3; let j1 := c / 3 % 4; let j2 := c / 12 % 2; let j3 := c / 24
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f6 x.f30) (E2_invOut j3 x.f18 x.f42)))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f7 x.f31) (E2_invOut j3 x.f19 x.f43)))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f6 x.f30) (E2_invOut j3 x.f18 x.f42)))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f0 x.f24) (E2_invOut j3 x.f12 x.f36))) ((E2_invOut j2 (E2_invOut j3 x.f3 x.f27) (E2_invOut j3 x.f15 x.f39)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f7 x.f31) (E2_invOut j3 x.f19 x.f43))))) fun y0 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f8 x.f32) (E2_invOut j3 x.f20 x.f44)))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f10 x.f34) (E2_invOut j3 x.f22 x.f46)))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f8 x.f32) (E2_invOut j3 x.f20 x.f44)))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f1 x.f25) (E2_invOut j3 x.f13 x.f37))) ((E2_invOut j2 (E2_invOut j3 x.f4 x.f28) (E2_invOut j3 x.f16 x.f40)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f10 x.f34) (E2_invOut j3 x.f22 x.f46))))) fun y1 =>
  bindZ (if j1 = 0 then Nat.add (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f9 x.f33) (E2_invOut j3 x.f21 x.f45)))) else if j1 = 1 then Nat.add (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f11 x.f35) (E2_invOut j3 x.f23 x.f47)))) else if j1 = 2 then sb (96 * nodes) (Nat.add ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f9 x.f33) (E2_invOut j3 x.f21 x.f45)))) else sb (96 * nodes) (sb (96 * nodes) ((E2_invOut j2 (E2_invOut j3 x.f2 x.f26) (E2_invOut j3 x.f14 x.f38))) ((E2_invOut j2 (E2_invOut j3 x.f5 x.f29) (E2_invOut j3 x.f17 x.f41)))) (Nat.mul 2 ((E2_invOut j2 (E2_invOut j3 x.f11 x.f35) (E2_invOut j3 x.f23 x.f47))))) fun y2 =>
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
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 48) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 3 < 3 := Nat.mod_lt c (by decide)
  have hj1 : c / 3 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hj2 : c / 12 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdiv2 : c / 3 / 4 = c / 12 := Nat.div_div_eq_div_mul c 3 4
  have hj3 : c / 24 < 2 := by omega
  have hdiv3 : c / 12 / 2 = c / 24 := Nat.div_div_eq_div_mul c 12 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd, hMul]
  have hn0 : (stage3 (ZMod M96)).n = 3 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ (c % 3) hmod]
  congr 1
  unfold stage2 stage4
  simp only [hdiv2, hdiv3]
  interval_cases (c / 24) <;> interval_cases (c / 12 % 2) <;> interval_cases (c / 3 % 4) <;> (refine Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_) <;> simp [sb_cast hM96, two_mul])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
private def P1 : List ℕ := [0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45]
private def N1 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47]
private def P2 : List ℕ := [1,4,7,10,13,16,19,22,25,28,31,34,37,40,43,46]
private def N2 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,47]
private def P3 : List ℕ := [0,1,2,6,7,8,12,13,14,18,19,20,24,25,26,30,31,32,36,37,38,42,43,44]
private def N3 : List ℕ := [3,4,5,9,10,11,15,16,17,21,22,23,27,28,29,33,34,35,39,40,41,45,46,47]
private def P4 : List ℕ := [0,5,6,11,12,17,18,23,24,29,30,35,36,41,42,47]
private def N4 : List ℕ := [2,3,8,9,14,15,20,21,26,27,32,33,38,39,44,45]
private def P5 : List ℕ := [1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47]
private def N5 : List ℕ := [2,4,8,10,14,16,20,22,26,28,32,34,38,40,44,46]
private def P6 : List ℕ := [0,1,2,12,13,14,24,25,26,36,37,38]
private def N6 : List ℕ := [6,7,8,18,19,20,30,31,32,42,43,44]
private def P7 : List ℕ := [3,4,5,15,16,17,27,28,29,39,40,41]
private def N7 : List ℕ := [9,10,11,21,22,23,33,34,35,45,46,47]
private def P8 : List ℕ := [0,8,12,20,24,32,36,44]
private def N8 : List ℕ := [2,6,14,18,26,30,38,42]
private def P9 : List ℕ := [1,8,13,20,25,32,37,44]
private def N9 : List ℕ := [2,7,14,19,26,31,38,43]
private def P10 : List ℕ := [3,11,15,23,27,35,39,47]
private def N10 : List ℕ := [5,9,17,21,29,33,41,45]
private def P11 : List ℕ := [4,11,16,23,28,35,40,47]
private def N11 : List ℕ := [5,10,17,22,29,34,41,46]
private def P12 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31,32,33,34,35]
private def N12 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23,36,37,38,39,40,41,42,43,44,45,46,47]
private def P13 : List ℕ := [0,3,6,9,14,17,20,23,24,27,30,33,38,41,44,47]
private def N13 : List ℕ := [2,5,8,11,12,15,18,21,26,29,32,35,36,39,42,45]
private def P14 : List ℕ := [1,4,7,10,14,17,20,23,25,28,31,34,38,41,44,47]
private def N14 : List ℕ := [2,5,8,11,13,16,19,22,26,29,32,35,37,40,43,46]
private def P15 : List ℕ := [0,1,2,6,7,8,15,16,17,21,22,23,24,25,26,30,31,32,39,40,41,45,46,47]
private def N15 : List ℕ := [3,4,5,9,10,11,12,13,14,18,19,20,27,28,29,33,34,35,36,37,38,42,43,44]
private def P16 : List ℕ := [0,5,6,11,14,15,20,21,24,29,30,35,38,39,44,45]
private def N16 : List ℕ := [2,3,8,9,12,17,18,23,26,27,32,33,36,41,42,47]
private def P17 : List ℕ := [1,5,7,11,14,16,20,22,25,29,31,35,38,40,44,46]
private def N17 : List ℕ := [2,4,8,10,13,17,19,23,26,28,32,34,37,41,43,47]
private def P18 : List ℕ := [0,1,2,18,19,20,24,25,26,42,43,44]
private def N18 : List ℕ := [6,7,8,12,13,14,30,31,32,36,37,38]
private def P19 : List ℕ := [3,4,5,21,22,23,27,28,29,45,46,47]
private def N19 : List ℕ := [9,10,11,15,16,17,33,34,35,39,40,41]
private def P20 : List ℕ := [0,8,14,18,24,32,38,42]
private def N20 : List ℕ := [2,6,12,20,26,30,36,44]
private def P21 : List ℕ := [1,8,14,19,25,32,38,43]
private def N21 : List ℕ := [2,7,13,20,26,31,37,44]
private def P22 : List ℕ := [3,11,17,21,27,35,41,45]
private def N22 : List ℕ := [5,9,15,23,29,33,39,47]
private def P23 : List ℕ := [4,11,17,22,28,35,41,46]
private def N23 : List ℕ := [5,10,16,23,29,34,40,47]
private def P24 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def N24 : List ℕ := [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]
private def P25 : List ℕ := [0,3,6,9,12,15,18,21,26,29,32,35,38,41,44,47]
private def N25 : List ℕ := [2,5,8,11,14,17,20,23,24,27,30,33,36,39,42,45]
private def P26 : List ℕ := [1,4,7,10,13,16,19,22,26,29,32,35,38,41,44,47]
private def N26 : List ℕ := [2,5,8,11,14,17,20,23,25,28,31,34,37,40,43,46]
private def P27 : List ℕ := [0,1,2,6,7,8,12,13,14,18,19,20,27,28,29,33,34,35,39,40,41,45,46,47]
private def N27 : List ℕ := [3,4,5,9,10,11,15,16,17,21,22,23,24,25,26,30,31,32,36,37,38,42,43,44]
private def P28 : List ℕ := [0,5,6,11,12,17,18,23,26,27,32,33,38,39,44,45]
private def N28 : List ℕ := [2,3,8,9,14,15,20,21,24,29,30,35,36,41,42,47]
private def P29 : List ℕ := [1,5,7,11,13,17,19,23,26,28,32,34,38,40,44,46]
private def N29 : List ℕ := [2,4,8,10,14,16,20,22,25,29,31,35,37,41,43,47]
private def P30 : List ℕ := [0,1,2,12,13,14,30,31,32,42,43,44]
private def N30 : List ℕ := [6,7,8,18,19,20,24,25,26,36,37,38]
private def P31 : List ℕ := [3,4,5,15,16,17,33,34,35,45,46,47]
private def N31 : List ℕ := [9,10,11,21,22,23,27,28,29,39,40,41]
private def P32 : List ℕ := [0,8,12,20,26,30,38,42]
private def N32 : List ℕ := [2,6,14,18,24,32,36,44]
private def P33 : List ℕ := [1,8,13,20,26,31,38,43]
private def N33 : List ℕ := [2,7,14,19,25,32,37,44]
private def P34 : List ℕ := [3,11,15,23,29,33,41,45]
private def N34 : List ℕ := [5,9,17,21,27,35,39,47]
private def P35 : List ℕ := [4,11,16,23,29,34,41,46]
private def N35 : List ℕ := [5,10,17,22,28,35,40,47]
private def P36 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,36,37,38,39,40,41,42,43,44,45,46,47]
private def N36 : List ℕ := [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
private def P37 : List ℕ := [0,3,6,9,14,17,20,23,26,29,32,35,36,39,42,45]
private def N37 : List ℕ := [2,5,8,11,12,15,18,21,24,27,30,33,38,41,44,47]
private def P38 : List ℕ := [1,4,7,10,14,17,20,23,26,29,32,35,37,40,43,46]
private def N38 : List ℕ := [2,5,8,11,13,16,19,22,25,28,31,34,38,41,44,47]
private def P39 : List ℕ := [0,1,2,6,7,8,15,16,17,21,22,23,27,28,29,33,34,35,36,37,38,42,43,44]
private def N39 : List ℕ := [3,4,5,9,10,11,12,13,14,18,19,20,24,25,26,30,31,32,39,40,41,45,46,47]
private def P40 : List ℕ := [0,5,6,11,14,15,20,21,26,27,32,33,36,41,42,47]
private def N40 : List ℕ := [2,3,8,9,12,17,18,23,24,29,30,35,38,39,44,45]
private def P41 : List ℕ := [1,5,7,11,14,16,20,22,26,28,32,34,37,41,43,47]
private def N41 : List ℕ := [2,4,8,10,13,17,19,23,25,29,31,35,38,40,44,46]
private def P42 : List ℕ := [0,1,2,18,19,20,30,31,32,36,37,38]
private def N42 : List ℕ := [6,7,8,12,13,14,24,25,26,42,43,44]
private def P43 : List ℕ := [3,4,5,21,22,23,33,34,35,39,40,41]
private def N43 : List ℕ := [9,10,11,15,16,17,27,28,29,45,46,47]
private def P44 : List ℕ := [0,8,14,18,26,30,36,44]
private def N44 : List ℕ := [2,6,12,20,24,32,38,42]
private def P45 : List ℕ := [1,8,14,19,26,31,37,44]
private def N45 : List ℕ := [2,7,13,20,25,32,38,43]
private def P46 : List ℕ := [3,11,17,21,29,33,39,47]
private def N46 : List ℕ := [5,9,15,23,27,35,41,45]
private def P47 : List ℕ := [4,11,17,22,29,34,40,47]
private def N47 : List ℕ := [5,10,16,23,28,35,41,46]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1.1 = ∑ c ∈ range 48, (sgn 0 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.1.2.re = ∑ c ∈ range 48, (sgn 1 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.1.2.im = ∑ c ∈ range 48, (sgn 2 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.1.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.1.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.1.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.1.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.1.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 0 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).1.1.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 0 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).1.1.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 0 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).1.2.1.1 = ∑ c ∈ range 48, (sgn 0 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).1.2.1.2.re = ∑ c ∈ range 48, (sgn 1 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).1.2.1.2.im = ∑ c ∈ range 48, (sgn 2 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).1.2.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).1.2.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).1.2.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).1.2.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 1 0) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).1.2.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 1 0) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P19, N19, List.sum_cons]; ring
private theorem fl20 (u : ℕ → S) : (fw u).1.2.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 1 0) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P20, N20, List.sum_cons]; ring
private theorem fl21 (u : ℕ → S) : (fw u).1.2.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 1 0) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P21, N21, List.sum_cons]; ring
private theorem fl22 (u : ℕ → S) : (fw u).1.2.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 1 0) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P22, N22, List.sum_cons]; ring
private theorem fl23 (u : ℕ → S) : (fw u).1.2.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 1 0) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P23, N23, List.sum_cons]; ring
private theorem fl24 (u : ℕ → S) : (fw u).2.1.1.1 = ∑ c ∈ range 48, (sgn 0 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P24, N24, List.sum_cons]; ring
private theorem fl25 (u : ℕ → S) : (fw u).2.1.1.2.re = ∑ c ∈ range 48, (sgn 1 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P25, N25, List.sum_cons]; ring
private theorem fl26 (u : ℕ → S) : (fw u).2.1.1.2.im = ∑ c ∈ range 48, (sgn 2 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P26, N26, List.sum_cons]; ring
private theorem fl27 (u : ℕ → S) : (fw u).2.1.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P27, N27, List.sum_cons]; ring
private theorem fl28 (u : ℕ → S) : (fw u).2.1.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P28, N28, List.sum_cons]; ring
private theorem fl29 (u : ℕ → S) : (fw u).2.1.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P29, N29, List.sum_cons]; ring
private theorem fl30 (u : ℕ → S) : (fw u).2.1.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 0 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P30, N30, List.sum_cons]; ring
private theorem fl31 (u : ℕ → S) : (fw u).2.1.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 0 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P31, N31, List.sum_cons]; ring
private theorem fl32 (u : ℕ → S) : (fw u).2.1.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 0 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P32, N32, List.sum_cons]; ring
private theorem fl33 (u : ℕ → S) : (fw u).2.1.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 0 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P33, N33, List.sum_cons]; ring
private theorem fl34 (u : ℕ → S) : (fw u).2.1.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 0 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P34, N34, List.sum_cons]; ring
private theorem fl35 (u : ℕ → S) : (fw u).2.1.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 0 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P35, N35, List.sum_cons]; ring
private theorem fl36 (u : ℕ → S) : (fw u).2.2.1.1 = ∑ c ∈ range 48, (sgn 0 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1 1) P36 N36]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P36, N36, List.sum_cons]; ring
private theorem fl37 (u : ℕ → S) : (fw u).2.2.1.2.re = ∑ c ∈ range 48, (sgn 1 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1 1) P37 N37]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P37, N37, List.sum_cons]; ring
private theorem fl38 (u : ℕ → S) : (fw u).2.2.1.2.im = ∑ c ∈ range 48, (sgn 2 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1 1) P38 N38]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P38, N38, List.sum_cons]; ring
private theorem fl39 (u : ℕ → S) : (fw u).2.2.2.1.1 = ∑ c ∈ range 48, (sgn 0 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1 1) P39 N39]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P39, N39, List.sum_cons]; ring
private theorem fl40 (u : ℕ → S) : (fw u).2.2.2.1.2.re = ∑ c ∈ range 48, (sgn 1 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1 1) P40 N40]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P40, N40, List.sum_cons]; ring
private theorem fl41 (u : ℕ → S) : (fw u).2.2.2.1.2.im = ∑ c ∈ range 48, (sgn 2 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1 1) P41 N41]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P41, N41, List.sum_cons]; ring
private theorem fl42 (u : ℕ → S) : (fw u).2.2.2.2.re.1 = ∑ c ∈ range 48, (sgn 0 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 2 1 1) P42 N42]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P42, N42, List.sum_cons]; ring
private theorem fl43 (u : ℕ → S) : (fw u).2.2.2.2.im.1 = ∑ c ∈ range 48, (sgn 0 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 3 1 1) P43 N43]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P43, N43, List.sum_cons]; ring
private theorem fl44 (u : ℕ → S) : (fw u).2.2.2.2.re.2.re = ∑ c ∈ range 48, (sgn 1 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 2 1 1) P44 N44]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P44, N44, List.sum_cons]; ring
private theorem fl45 (u : ℕ → S) : (fw u).2.2.2.2.re.2.im = ∑ c ∈ range 48, (sgn 2 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 2 1 1) P45 N45]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P45, N45, List.sum_cons]; ring
private theorem fl46 (u : ℕ → S) : (fw u).2.2.2.2.im.2.re = ∑ c ∈ range 48, (sgn 1 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 3 1 1) P46 N46]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P46, N46, List.sum_cons]; ring
private theorem fl47 (u : ℕ → S) : (fw u).2.2.2.2.im.2.im = ∑ c ∈ range 48, (sgn 2 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 3 1 1) P47 N47]; simp [fw, tfQ, comp, unitTf, stage2, stage3, stage4, P47, N47, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 48 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def get_Qi_Qw (x : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1 | 3 => x.2.2 | _ => 0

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
private def initB4Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7))
private noncomputable def initB4 : (ℕ × ℕ) := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P8) (sumL r N8), sb (24 * len 2) (sumL r P9) (sumL r N9)), (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11)))
private noncomputable def initB5 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P12) (sumL r N12)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P13) (sumL r N13), sb (24 * len 2) (sumL r P14) (sumL r N14))
private noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk7 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB8Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P15) (sumL r N15)
private noncomputable def initB8 : ℕ := initB8Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk8 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB8) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB9Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P16) (sumL r N16), sb (24 * len 2) (sumL r P17) (sumL r N17))
private noncomputable def initB9 : (ℕ × ℕ) := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB10Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19))
private noncomputable def initB10 : (ℕ × ℕ) := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB11Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P20) (sumL r N20), sb (24 * len 2) (sumL r P21) (sumL r N21)), (sb (24 * len 2) (sumL r P22) (sumL r N22), sb (24 * len 2) (sumL r P23) (sumL r N23)))
private noncomputable def initB11 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB11 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB11 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b11GetLW (i : ℕ) : LeafWin := b11LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F0 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB13Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P25) (sumL r N25), sb (24 * len 2) (sumL r P26) (sumL r N26))
private noncomputable def initB13 : (ℕ × ℕ) := initB13Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk13 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB14Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P27) (sumL r N27)
private noncomputable def initB14 : ℕ := initB14Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk14 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB15Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29))
private noncomputable def initB15 : (ℕ × ℕ) := initB15Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk15 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB16Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31))
private noncomputable def initB16 : (ℕ × ℕ) := initB16Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk16 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB16) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB17Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P32) (sumL r N32), sb (24 * len 2) (sumL r P33) (sumL r N33)), (sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35)))
private noncomputable def initB17 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB17Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b17LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB17 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB17 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b17GetLW (i : ℕ) : LeafWin := b17LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b17F0 : { r : List (ℕ × ℕ) // r = finChunk b17GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b17GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB18Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P36) (sumL r N36)
private noncomputable def initB18 : ℕ := initB18Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk18 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB18) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB19Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P37) (sumL r N37), sb (24 * len 2) (sumL r P38) (sumL r N38))
private noncomputable def initB19 : (ℕ × ℕ) := initB19Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk19 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB19) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB20Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P39) (sumL r N39)
private noncomputable def initB20 : ℕ := initB20Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk20 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB20) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB21Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P40) (sumL r N40), sb (24 * len 2) (sumL r P41) (sumL r N41))
private noncomputable def initB21 : (ℕ × ℕ) := initB21Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk21 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB21) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB22Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P42) (sumL r N42), sb (24 * len 2) (sumL r P43) (sumL r N43))
private noncomputable def initB22 : (ℕ × ℕ) := initB22Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk22 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB22) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB23Fn (r : ℕ → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) := ((sb (24 * len 2) (sumL r P44) (sumL r N44), sb (24 * len 2) (sumL r P45) (sumL r N45)), (sb (24 * len 2) (sumL r P46) (sumL r N46), sb (24 * len 2) (sumL r P47) (sumL r N47)))
private noncomputable def initB23 : ((ℕ × ℕ) × (ℕ × ℕ)) := initB23Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b23LW : { r : List LeafWin // r = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB23 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (qwOps (natOpsZ N))) 4 get_Qi_Qw initB23 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b23GetLW (i : ℕ) : LeafWin := b23LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b23F0 : { r : List (ℕ × ℕ) // r = finChunk b23GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b23GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q104 lastLoV_q104) fun loTab =>
  bindZ (buildLinTabS hiLineW_q104 lastHiV_q104) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨A27AMod100.Q100.fullLo_0, (blkL blk1.1 0), (blkL blk1.1 1), (blkL blk2.1 0), (blkL blk3.1 0), (blkL blk3.1 1), (blkL blk4.1 0), (blkL blk4.1 1), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (blkL blk6.1 0), (blkL blk7.1 0), (blkL blk7.1 1), (blkL blk8.1 0), (blkL blk9.1 0), (blkL blk9.1 1), (blkL blk10.1 0), (blkL blk10.1 1), (g1 b11F0.1 0), (g1 b11F0.1 1), (g1 b11F0.1 2), (g1 b11F0.1 3), A27AMod100.Q100.fullLo_20, (blkL blk13.1 0), (blkL blk13.1 1), (blkL blk14.1 0), (blkL blk15.1 0), (blkL blk15.1 1), (blkL blk16.1 0), (blkL blk16.1 1), (g1 b17F0.1 0), (g1 b17F0.1 1), (g1 b17F0.1 2), (g1 b17F0.1 3), (blkL blk18.1 0), (blkL blk19.1 0), (blkL blk19.1 1), (blkL blk20.1 0), (blkL blk21.1 0), (blkL blk21.1 1), (blkL blk22.1 0), (blkL blk22.1 1), (g1 b23F0.1 0), (g1 b23F0.1 1), (g1 b23F0.1 2), (g1 b23F0.1 3)⟩ ⟨A27AMod100.Q100.fullHi_0, (blkH blk1.1 0), (blkH blk1.1 1), (blkH blk2.1 0), (blkH blk3.1 0), (blkH blk3.1 1), (blkH blk4.1 0), (blkH blk4.1 1), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (blkH blk6.1 0), (blkH blk7.1 0), (blkH blk7.1 1), (blkH blk8.1 0), (blkH blk9.1 0), (blkH blk9.1 1), (blkH blk10.1 0), (blkH blk10.1 1), (g2 b11F0.1 0), (g2 b11F0.1 1), (g2 b11F0.1 2), (g2 b11F0.1 3), A27AMod100.Q100.fullHi_20, (blkH blk13.1 0), (blkH blk13.1 1), (blkH blk14.1 0), (blkH blk15.1 0), (blkH blk15.1 1), (blkH blk16.1 0), (blkH blk16.1 1), (g2 b17F0.1 0), (g2 b17F0.1 1), (g2 b17F0.1 2), (g2 b17F0.1 3), (blkH blk18.1 0), (blkH blk19.1 0), (blkH blk19.1 1), (blkH blk20.1 0), (blkH blk21.1 0), (blkH blk21.1 1), (blkH blk22.1 0), (blkH blk22.1 1), (g2 b23F0.1 0), (g2 b23F0.1 1), (g2 b23F0.1 2), (g2 b23F0.1 3)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 104 :=
  mkGroupSpec 48 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 48, res c < 104 := G.res_lt
private theorem dl_spec_all : ∀ r < 104, r.Coprime 104 → dl r < 48 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 a3 : ℕ) (h0 : a0 < 3 := by decide) (h1 : a1 < 4 := by decide) (h2 : a2 < 2 := by decide) (h3 : a3 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 a3 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 a3 c h0 h1 h2 h3 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 48) :
    rowExp c = packed 24 n1 (fun i => count 104 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 48 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsB.length ∧ unitSlotsB.getD (slotIdx.getD j 0) 0 = 100 + res j)) = true := by decide
  have hm := (allRange_eq 6 48 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowB_eq_packed (slotIdx.getD c 0) 104 100 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q104 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 48) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 104 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 48, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk



private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 0) A27AMod100.Q100.fullLo_0 A27AMod100.Q100.fullHi_0 := by
  have hp0 : tPair G M96 (sgn 0 0 0 0) A27AMod100.Q100.fullLo_0 A27AMod100.Q100.fullHi_0 := by
    have hs := A27AMod100.Q100.tpair_0 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod100.Q100.G G (by decide) (by decide) (by decide : 4 ∣ 100) (by decide : 4 ∣ 104) (A27AMod100.Q100.sgn 0 0 0) (sgn 0 0 0 0) (fun r => ([0, 1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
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
    rw [hz, ← A27AStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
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
    rw [hz, ← A27AStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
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
    rw [hz, ← A27AStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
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
    rw [hz, ← A27AStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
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
private abbrev block12_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0 1) A27AMod100.Q100.fullLo_20 A27AMod100.Q100.fullHi_20 := by
  have hp0 : tPair G M96 (sgn 0 0 0 1) A27AMod100.Q100.fullLo_20 A27AMod100.Q100.fullHi_20 := by
    have hs := A27AMod100.Q100.tpair_20 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod100.Q100.G G (by decide) (by decide) (by decide : 4 ∣ 100) (by decide : 4 ∣ 104) (A27AMod100.Q100.sgn 0 0 1) (sgn 0 0 0 1) (fun r => ([0, 1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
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
    rw [hz, ← A27AStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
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
    rw [hz, ← A27AStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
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
    rw [hz, ← A27AStride4Fast.qi_fst_pow _ k, ← htf]; dsimp only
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
    rw [hz, ← A27AStride4Fast.qi_snd_pow _ k, ← htf]; dsimp only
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
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 104) (hc : a.Coprime 104) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q104 lastLoV_q104))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q104 lastHiV_q104))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 104 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 104 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 104 a x - (x : ℝ) / ((104 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 48 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (104 : ℕ).totient = 48 := by decide
  have habs : ∀ k < nodes, |((104 : ℕ).totient : ℤ) * shortLoGen 104 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((104 : ℕ).totient : ℤ) * shortHiGen 104 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 104 48 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((104 : ℕ).totient : ℤ) * shortLoGen 104 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 48 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((104 : ℕ).totient : ℤ) * shortHiGen 104 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 48 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((104 : ℕ).totient : ℤ) * shortLoGen 104 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((104 : ℕ).totient : ℤ) * shortHiGen 104 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 2 104 36 8 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 104 B0 logBin a (4 * (start + k))) (shortHiGen 104 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 104 : ℝ) * A27AIntegerNode.psi 104 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 104) (E := 36) (E0 := 8) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 104 B0 a _).1, (shortBox16_eq 104 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q104
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 104) (E := 36) (E0 := 8) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q104 {a x : ℕ} (ha : a < 104) (hc : a.Coprime 104) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 104 a x - (x : ℝ) / ((104 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 104 a x - (x : ℝ) / ((104 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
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
      checkAll (buildLinTabS loLineW_q104 lastLoV_q104) (buildLinTabS hiLineW_q104 lastHiV_q104) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ = true →
      |A27AIntegerNode.psi 104 a x - (x : ℝ) / ((104 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 l44 l45 l46 l47 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 104 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 104 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ hM96 ha hc hx10 hx11 linSpec_q104.1 linSpec_q104.2.1 rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm)))) (Prod.ext (Prod.ext ((a3.1.trans (fl3 uL).symm)) (QuadraticAlgebra.ext ((a4.1.trans (fl4 uL).symm)) ((a5.1.trans (fl5 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a6.1.trans (fl6 uL).symm)) (QuadraticAlgebra.ext ((a8.1.trans (fl8 uL).symm)) ((a9.1.trans (fl9 uL).symm)))) (Prod.ext ((a7.1.trans (fl7 uL).symm)) (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))))))) (Prod.ext (Prod.ext ((a12.1.trans (fl12 uL).symm)) (QuadraticAlgebra.ext ((a13.1.trans (fl13 uL).symm)) ((a14.1.trans (fl14 uL).symm)))) (Prod.ext (Prod.ext ((a15.1.trans (fl15 uL).symm)) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (QuadraticAlgebra.ext ((a20.1.trans (fl20 uL).symm)) ((a21.1.trans (fl21 uL).symm)))) (Prod.ext ((a19.1.trans (fl19 uL).symm)) (QuadraticAlgebra.ext ((a22.1.trans (fl22 uL).symm)) ((a23.1.trans (fl23 uL).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a24.1.trans (fl24 uL).symm)) (QuadraticAlgebra.ext ((a25.1.trans (fl25 uL).symm)) ((a26.1.trans (fl26 uL).symm)))) (Prod.ext (Prod.ext ((a27.1.trans (fl27 uL).symm)) (QuadraticAlgebra.ext ((a28.1.trans (fl28 uL).symm)) ((a29.1.trans (fl29 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a30.1.trans (fl30 uL).symm)) (QuadraticAlgebra.ext ((a32.1.trans (fl32 uL).symm)) ((a33.1.trans (fl33 uL).symm)))) (Prod.ext ((a31.1.trans (fl31 uL).symm)) (QuadraticAlgebra.ext ((a34.1.trans (fl34 uL).symm)) ((a35.1.trans (fl35 uL).symm))))))) (Prod.ext (Prod.ext ((a36.1.trans (fl36 uL).symm)) (QuadraticAlgebra.ext ((a37.1.trans (fl37 uL).symm)) ((a38.1.trans (fl38 uL).symm)))) (Prod.ext (Prod.ext ((a39.1.trans (fl39 uL).symm)) (QuadraticAlgebra.ext ((a40.1.trans (fl40 uL).symm)) ((a41.1.trans (fl41 uL).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a42.1.trans (fl42 uL).symm)) (QuadraticAlgebra.ext ((a44.1.trans (fl44 uL).symm)) ((a45.1.trans (fl45 uL).symm)))) (Prod.ext ((a43.1.trans (fl43 uL).symm)) (QuadraticAlgebra.ext ((a46.1.trans (fl46 uL).symm)) ((a47.1.trans (fl47 uL).symm))))))))) (Prod.ext (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm)))) (Prod.ext (Prod.ext ((a3.2.trans (fl3 uH).symm)) (QuadraticAlgebra.ext ((a4.2.trans (fl4 uH).symm)) ((a5.2.trans (fl5 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a6.2.trans (fl6 uH).symm)) (QuadraticAlgebra.ext ((a8.2.trans (fl8 uH).symm)) ((a9.2.trans (fl9 uH).symm)))) (Prod.ext ((a7.2.trans (fl7 uH).symm)) (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))))))) (Prod.ext (Prod.ext ((a12.2.trans (fl12 uH).symm)) (QuadraticAlgebra.ext ((a13.2.trans (fl13 uH).symm)) ((a14.2.trans (fl14 uH).symm)))) (Prod.ext (Prod.ext ((a15.2.trans (fl15 uH).symm)) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (QuadraticAlgebra.ext ((a20.2.trans (fl20 uH).symm)) ((a21.2.trans (fl21 uH).symm)))) (Prod.ext ((a19.2.trans (fl19 uH).symm)) (QuadraticAlgebra.ext ((a22.2.trans (fl22 uH).symm)) ((a23.2.trans (fl23 uH).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a24.2.trans (fl24 uH).symm)) (QuadraticAlgebra.ext ((a25.2.trans (fl25 uH).symm)) ((a26.2.trans (fl26 uH).symm)))) (Prod.ext (Prod.ext ((a27.2.trans (fl27 uH).symm)) (QuadraticAlgebra.ext ((a28.2.trans (fl28 uH).symm)) ((a29.2.trans (fl29 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a30.2.trans (fl30 uH).symm)) (QuadraticAlgebra.ext ((a32.2.trans (fl32 uH).symm)) ((a33.2.trans (fl33 uH).symm)))) (Prod.ext ((a31.2.trans (fl31 uH).symm)) (QuadraticAlgebra.ext ((a34.2.trans (fl34 uH).symm)) ((a35.2.trans (fl35 uH).symm))))))) (Prod.ext (Prod.ext ((a36.2.trans (fl36 uH).symm)) (QuadraticAlgebra.ext ((a37.2.trans (fl37 uH).symm)) ((a38.2.trans (fl38 uH).symm)))) (Prod.ext (Prod.ext ((a39.2.trans (fl39 uH).symm)) (QuadraticAlgebra.ext ((a40.2.trans (fl40 uH).symm)) ((a41.2.trans (fl41 uH).symm)))) (QuadraticAlgebra.ext (Prod.ext ((a42.2.trans (fl42 uH).symm)) (QuadraticAlgebra.ext ((a44.2.trans (fl44 uH).symm)) ((a45.2.trans (fl45 uH).symm)))) (Prod.ext ((a43.2.trans (fl43 uH).symm)) (QuadraticAlgebra.ext ((a46.2.trans (fl46 uH).symm)) ((a47.2.trans (fl47 uH).symm))))))))) hchk
  exact hwrap A27AMod100.Q100.fullLo_0 (blkL blk1.1 0) (blkL blk1.1 1) (blkL blk2.1 0) (blkL blk3.1 0) (blkL blk3.1 1) (blkL blk4.1 0) (blkL blk4.1 1) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (blkL blk6.1 0) (blkL blk7.1 0) (blkL blk7.1 1) (blkL blk8.1 0) (blkL blk9.1 0) (blkL blk9.1 1) (blkL blk10.1 0) (blkL blk10.1 1) (g1 b11F0.1 0) (g1 b11F0.1 1) (g1 b11F0.1 2) (g1 b11F0.1 3) A27AMod100.Q100.fullLo_20 (blkL blk13.1 0) (blkL blk13.1 1) (blkL blk14.1 0) (blkL blk15.1 0) (blkL blk15.1 1) (blkL blk16.1 0) (blkL blk16.1 1) (g1 b17F0.1 0) (g1 b17F0.1 1) (g1 b17F0.1 2) (g1 b17F0.1 3) (blkL blk18.1 0) (blkL blk19.1 0) (blkL blk19.1 1) (blkL blk20.1 0) (blkL blk21.1 0) (blkL blk21.1 1) (blkL blk22.1 0) (blkL blk22.1 1) (g1 b23F0.1 0) (g1 b23F0.1 1) (g1 b23F0.1 2) (g1 b23F0.1 3) A27AMod100.Q100.fullHi_0 (blkH blk1.1 0) (blkH blk1.1 1) (blkH blk2.1 0) (blkH blk3.1 0) (blkH blk3.1 1) (blkH blk4.1 0) (blkH blk4.1 1) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (blkH blk6.1 0) (blkH blk7.1 0) (blkH blk7.1 1) (blkH blk8.1 0) (blkH blk9.1 0) (blkH blk9.1 1) (blkH blk10.1 0) (blkH blk10.1 1) (g2 b11F0.1 0) (g2 b11F0.1 1) (g2 b11F0.1 2) (g2 b11F0.1 3) A27AMod100.Q100.fullHi_20 (blkH blk13.1 0) (blkH blk13.1 1) (blkH blk14.1 0) (blkH blk15.1 0) (blkH blk15.1 1) (blkH blk16.1 0) (blkH blk16.1 1) (g2 b17F0.1 0) (g2 b17F0.1 1) (g2 b17F0.1 2) (g2 b17F0.1 3) (blkH blk18.1 0) (blkH blk19.1 0) (blkH blk19.1 1) (blkH blk20.1 0) (blkH blk21.1 0) (blkH blk21.1 1) (blkH blk22.1 0) (blkH blk22.1 1) (g2 b23F0.1 0) (g2 b23F0.1 1) (g2 b23F0.1 2) (g2 b23F0.1 3) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hb36 hb37 hb38 hb39 hb40 hb41 hb42 hb43 hb44 hb45 hb46 hb47 hv

end Q104

theorem bound_q104 {a x : ℕ} (ha : a < 104) (hc : a.Coprime 104) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 104 a x - (x : ℝ) / ((104 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q104.bound_q104 ha hc hx10 hx11

end
end A27AMod104
