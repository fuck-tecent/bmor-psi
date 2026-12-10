import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.BanksB
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod20
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D05
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D06

namespace A27AMod3640
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale18Edges A27AModCommon A27AHist18

noncomputable section
deriving instance DecidableEq for LeafWin
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q36 : ℕ := A27AModData.loLineW_q36
private def hiLineW_q36 : ℕ := A27AModData.hiLineW_q36
private def lastLoV_q36 : ℕ := 77371236978664551714985271
private def lastHiV_q36 : ℕ := 77371236981422562883547638

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q36_chkLast_ok : chkLastS 1 1 37 5 12 regW39 lastLoV_q36 lastHiV_q36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q36_chkBlk_0 : chkChunkS 7 74 0 1 1 37 5 12 regW39 loLineW_q36 hiLineW_q36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q36_chkBlk_1 : chkChunkS 7 74 74 1 1 37 5 12 regW39 loLineW_q36 hiLineW_q36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q36_chkBlk_2 : chkChunkS 7 74 148 1 1 37 5 12 regW39 loLineW_q36 hiLineW_q36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q36_chkBlk_3 : chkChunkS 7 73 222 1 1 37 5 12 regW39 loLineW_q36 hiLineW_q36 = true := by decide +kernel

private theorem q36_chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 37 5 12 regW39 loLineW_q36 hiLineW_q36 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) q36_chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) q36_chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) q36_chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) q36_chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q36 : LinSpec 36 37 5 loLineW_q36 hiLineW_q36 lastLoV_q36 lastHiV_q36 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 36) (qMulV := 1) (cMulV := 1) (E := 37) (E0 := 5) (phi := 12)
    (regW := regW39) (loLineW := loLineW_q36) (hiLineW := hiLineW_q36) (lastLoV := lastLoV_q36) (lastHiV := lastHiV_q36)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    q36_chkBlk_all q36_chkLast_ok

private def loLineW_q40 : ℕ := A27AModData.loLineW_q40
private def hiLineW_q40 : ℕ := A27AModData.hiLineW_q40
private def lastLoV_q40 : ℕ := 77371236978118775963381111
private def lastHiV_q40 : ℕ := 77371236981968238230642278

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q40_chkLast_ok : chkLastS 1 1 31 4 16 regW39 lastLoV_q40 lastHiV_q40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q40_chkBlk_0 : chkChunkS 7 74 0 1 1 31 4 16 regW39 loLineW_q40 hiLineW_q40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q40_chkBlk_1 : chkChunkS 7 74 74 1 1 31 4 16 regW39 loLineW_q40 hiLineW_q40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q40_chkBlk_2 : chkChunkS 7 74 148 1 1 31 4 16 regW39 loLineW_q40 hiLineW_q40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev q40_chkBlk_3 : chkChunkS 7 73 222 1 1 31 4 16 regW39 loLineW_q40 hiLineW_q40 = true := by decide +kernel

private theorem q40_chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 31 4 16 regW39 loLineW_q40 hiLineW_q40 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) q40_chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) q40_chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) q40_chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) q40_chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q40 : LinSpec 40 31 4 loLineW_q40 hiLineW_q40 lastLoV_q40 lastHiV_q40 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 40) (qMulV := 1) (cMulV := 1) (E := 31) (E0 := 4) (phi := 16)
    (regW := regW39) (loLineW := loLineW_q40) (hiLineW := hiLineW_q40) (lastLoV := lastLoV_q40) (lastHiV := lastHiV_q40)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    q40_chkBlk_all q40_chkLast_ok

namespace Q36

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 36
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 5 29 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 17 17 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 19 19 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 7 31 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 11 23 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 13 25 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 36 23 11 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 36 58140 [5, 17, 19] 1152 132372 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 36) (t : ℝ) :
    A27ADensity.points 36 (6 * A27ALogShort.wheel) a t = A27ADensity.points 36 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 6 ∣ 36)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 36 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (36 : ℕ).totient)) (37 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 36 36 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 36 180 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 36 3060 rank2Q :=
    A27AEndpointRank.extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 36 58140 rank3Q :=
    A27AEndpointRank.extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have hb0 : A27ADensity.ErrorBound 36 58140 ((1152 : ℝ) / 58140) ((132372 : ℝ) / 58140) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h3
      (fastScanW_sound (W := 32) (d := 14) (ps := [5, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 7) (by decide : (7 : ℕ).Coprime 58140)
    (by decide : (7 : ℕ).Coprime 36) (by decide +kernel : A27ADensity.Invertible 36 7) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 406980)
    (by decide : (11 : ℕ).Coprime 36) (by decide +kernel : A27ADensity.Invertible 36 11) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 4476780)
    (by decide : (13 : ℕ).Coprime 36) (by decide +kernel : A27ADensity.Invertible 36 13) hb2
  have hb4 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 58198140)
    (by decide : (23 : ℕ).Coprime 36) (by decide +kernel : A27ADensity.Invertible 36 23) hb3
  have hW : 58198140 * 23 = 6 * A27ALogShort.wheel := by decide
  rw [hW] at hb4
  have hphi : (36 : ℕ).totient = 12 := by decide
  have hrho : ((1152 : ℝ) / 58140) * (1 - 1 / (7 : ℝ)) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (36 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (2 * (((132372 : ℝ) / 58140))))) ≤ (37 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb4 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 36).all fun a => !decide (a.Coprime 36) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 12) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 5 * (A27ALogShort.wheel * 12))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 36 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (36 : ℕ).totient)) (5 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 36 36 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 36 180 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 36 3060 rank2Q :=
    A27AEndpointRank.extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 36 58140 rank3Q :=
    A27AEndpointRank.extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 36 406980 rank4Q :=
    A27AEndpointRank.extend (p := 7) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 36 4476780 rank5Q :=
    A27AEndpointRank.extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 36 58198140 rank6Q :=
    A27AEndpointRank.extend (p := 13) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 36 1338557220 rank7Q :=
    A27AEndpointRank.extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 1338557220 = 6 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 36 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 12)) (E0 := 5) (by decide) hrw ep_ok
  have hphi : (36 : ℕ).totient = 12 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 13, 25, 17, 5, 29, 19, 31, 7, 35, 23, 11]
private def dlList : List ℕ := [0, 0, 0, 0, 0, 4, 0, 8, 0, 0, 0, 11, 0, 1, 0, 0, 0, 3, 0, 6, 0, 0, 0, 10, 0, 2, 0, 0, 0, 5, 0, 7, 0, 0, 0, 9]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 3 + b % 3) % 3) + 3 * (((a / 3) % 2 + (b / 3) % 2) % 2) + 6 * ((a / 6 + b / 6) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 3 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T3 (S)))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage3 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
private def sgn (a0 a1 a2 c : ℕ) : ℤ := e3 a0 (c % 3) * e2 a1 ((c / 3) % 2) * e2 a2 (c / 6)
private theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 3) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 12) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e3 a0 (c % 3)| ≤ 1 := e3_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 3) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 6)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e3 a0 (c % 3)| * |e2 a1 ((c / 3) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e3 a0 (c % 3))]
  nlinarith [abs_nonneg (e2 a2 (c / 6)), mul_nonneg (abs_nonneg (e3 a0 (c % 3))) (abs_nonneg (e2 a1 ((c / 3) % 2)))]
private def slotIdx : List ℕ := [12, 16, 20, 17, 13, 21, 18, 22, 14, 23, 19, 15]
private abbrev E_36 (u : ℕ) := { x : ℕ // x = expRowB u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er0 : E_36 12 := by refine ⟨?v, haveI _x : ?v = expRowB (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er1 : E_36 16 := by refine ⟨?v, haveI _x : ?v = expRowB (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er2 : E_36 20 := by refine ⟨?v, haveI _x : ?v = expRowB (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er3 : E_36 17 := by refine ⟨?v, haveI _x : ?v = expRowB (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er4 : E_36 13 := by refine ⟨?v, haveI _x : ?v = expRowB (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er5 : E_36 21 := by refine ⟨?v, haveI _x : ?v = expRowB (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er6 : E_36 18 := by refine ⟨?v, haveI _x : ?v = expRowB (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er7 : E_36 22 := by refine ⟨?v, haveI _x : ?v = expRowB (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er8 : E_36 14 := by refine ⟨?v, haveI _x : ?v = expRowB (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er9 : E_36 23 := by refine ⟨?v, haveI _x : ?v = expRowB (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er10 : E_36 19 := by refine ⟨?v, haveI _x : ?v = expRowB (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er11 : E_36 15 := by refine ⟨?v, haveI _x : ?v = expRowB (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 12 → rowExp c = expRowB (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | _ + 12, h => absurd h (by omega)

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

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩), (((x.f3 : ℕ) : ZMod M96), ⟨((x.f4 : ℕ) : ZMod M96), ((x.f5 : ℕ) : ZMod M96)⟩)), ((((x.f6 : ℕ) : ZMod M96), ⟨((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96)⟩), (((x.f9 : ℕ) : ZMod M96), ⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩)))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 j : ℕ) : ℕ :=
  if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if j = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 3; let j1 := c / 3 % 2; let j2 := c / 6
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f6) (E2_invOut j2 x.f3 x.f9))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f7) (E2_invOut j2 x.f4 x.f10))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f8) (E2_invOut j2 x.f5 x.f11))) fun y2 =>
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
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 12) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 3 < 3 := Nat.mod_lt c (by decide)
  have hj1 : c / 3 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 6 < 2 := by omega
  have hdiv2 : c / 3 / 2 = c / 6 := Nat.div_div_eq_div_mul c 3 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage3 (ZMod M96)).n = 3 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ (c % 3) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 6) <;> interval_cases (c / 3 % 2) <;> (refine Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
private def P1 : List ℕ := [0,3,6,9]
private def N1 : List ℕ := [2,5,8,11]
private def P2 : List ℕ := [1,4,7,10]
private def N2 : List ℕ := [2,5,8,11]
private def P3 : List ℕ := [0,1,2,6,7,8]
private def N3 : List ℕ := [3,4,5,9,10,11]
private def P4 : List ℕ := [0,5,6,11]
private def N4 : List ℕ := [2,3,8,9]
private def P5 : List ℕ := [1,5,7,11]
private def N5 : List ℕ := [2,4,8,10]
private def P6 : List ℕ := [0,1,2,3,4,5]
private def N6 : List ℕ := [6,7,8,9,10,11]
private def P7 : List ℕ := [0,3,8,11]
private def N7 : List ℕ := [2,5,6,9]
private def P8 : List ℕ := [1,4,8,11]
private def N8 : List ℕ := [2,5,7,10]
private def P9 : List ℕ := [0,1,2,9,10,11]
private def N9 : List ℕ := [3,4,5,6,7,8]
private def P10 : List ℕ := [0,5,8,9]
private def N10 : List ℕ := [2,3,6,11]
private def P11 : List ℕ := [1,5,8,10]
private def N11 : List ℕ := [2,4,7,11]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 12, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.2.re = ∑ c ∈ range 12, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.2.im = ∑ c ∈ range 12, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 12, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.2.2.re = ∑ c ∈ range 12, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.2.2.im = ∑ c ∈ range 12, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 12, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).2.1.2.re = ∑ c ∈ range 12, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).2.1.2.im = ∑ c ∈ range 12, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 12, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).2.2.2.re = ∑ c ∈ range 12, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).2.2.2.im = ∑ c ∈ range 12, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage3, P11, N11, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 12 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def get_Qw (x : (ℕ × ℕ)) : ℕ → ℕ | 0 => x.1 | 1 => x.2 | _ => 0

private def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
private noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk0 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB1Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2))
private noncomputable def initB1 : (ℕ × ℕ) := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1LW : { r : List LeafWin // r = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB1 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1GetLW (i : ℕ) : LeafWin := b1LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F0 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 0 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 0 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F1 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 1 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 1 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB2Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P3) (sumL r N3)
private noncomputable def initB2 : ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk2 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB3Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P4) (sumL r N4), sb (24 * len 2) (sumL r P5) (sumL r N5))
private noncomputable def initB3 : (ℕ × ℕ) := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3LW : { r : List LeafWin // r = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB3 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3GetLW (i : ℕ) : LeafWin := b3LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F0 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 0 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 0 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F1 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 1 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 1 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P6) (sumL r N6)
private noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8))
private noncomputable def initB5 : (ℕ × ℕ) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 1 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 1 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P9) (sumL r N9)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11))
private noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7LW : { r : List LeafWin // r = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB7 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qwOps (natOpsZ N)) 2 get_Qw initB7 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7GetLW (i : ℕ) : LeafWin := b7LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F0 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 0 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 0 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F1 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 1 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 1 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q36 lastLoV_q36) fun loTab =>
  bindZ (buildLinTabS hiLineW_q36 lastHiV_q36) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (g1 b1F0.1 0), (g1 b1F1.1 0), (blkL blk2.1 0), (g1 b3F0.1 0), (g1 b3F1.1 0), (blkL blk4.1 0), (g1 b5F0.1 0), (g1 b5F1.1 0), (blkL blk6.1 0), (g1 b7F0.1 0), (g1 b7F1.1 0)⟩ ⟨(blkH blk0.1 0), (g2 b1F0.1 0), (g2 b1F1.1 0), (blkH blk2.1 0), (g2 b3F0.1 0), (g2 b3F1.1 0), (blkH blk4.1 0), (g2 b5F0.1 0), (g2 b5F1.1 0), (blkH blk6.1 0), (g2 b7F0.1 0), (g2 b7F1.1 0)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 36 :=
  mkGroupSpec 12 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 12, res c < 36 := G.res_lt
private theorem dl_spec_all : ∀ r < 36, r.Coprime 36 → dl r < 12 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 3 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 12) :
    rowExp c = packed 24 n1 (fun i => count 36 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 12 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsB.length ∧ unitSlotsB.getD (slotIdx.getD j 0) 0 = 28 + res j)) = true := by decide
  have hm := (allRange_eq 6 12 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowB_eq_packed (slotIdx.getD c 0) 36 28 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q36 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 12) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 36 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 12, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk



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
    tPair G M96 (sgn 1 0 0) (g1 b1F0.1 0) (g2 b1F0.1 0) ∧ tPair G M96 (sgn 2 0 0) (g1 b1F1.1 0) (g2 b1F1.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB1 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2 := by
    intro M hM
    dsimp only [initB1, initB1Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0) P1 N1 _ (fl1 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0) P2 N2 _ (fl2 _)
    exact QuadraticAlgebra.ext c0 c1
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qw (ZMod M)), z = castW (fun x : ℕ => (x : ZMod M)) initB1 ^ k → z.re = sumK G k M (sgn 1 0 0) ∧ z.im = sumK G k M (sgn 2 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl1 _, fl2 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qw (ZMod M)) (fun N => qwOps (natOpsZ N)) (fun M => castW (fun z : ℕ => (z : ZMod M))) (fun N M hM => qwGood (natGoodZ hM)) 2 get_Qw initB1 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 2, b1GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qw v1 i) (get_Qw v2 i) (get_Qw v3 i) (get_Qw v4 i) (get_Qw v5 i) (get_Qw v6 i) (get_Qw v7 i) := fun i hi => by dsimp only [b1GetLW]; rw [b1LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 0 0) (SA 1 0 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b1F0.2) (fHi 0 b1F0.2),
    mk (sgn 2 0 0) (SA 2 0 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 0 b1F1.2) (fHi 0 b1F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) (blkL blk2.1 0) (blkH blk2.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB2 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P3 N3 _ (fl3 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB2 blk2.1 blk2.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl3 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (g1 b3F0.1 0) (g2 b3F0.1 0) ∧ tPair G M96 (sgn 2 1 0) (g1 b3F1.1 0) (g2 b3F1.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P4 N4 _ (fl4 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P5 N5 _ (fl5 _)
    exact QuadraticAlgebra.ext c0 c1
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qw (ZMod M)), z = castW (fun x : ℕ => (x : ZMod M)) initB3 ^ k → z.re = sumK G k M (sgn 1 1 0) ∧ z.im = sumK G k M (sgn 2 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl4 _, fl5 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qw (ZMod M)) (fun N => qwOps (natOpsZ N)) (fun M => castW (fun z : ℕ => (z : ZMod M))) (fun N M hM => qwGood (natGoodZ hM)) 2 get_Qw initB3 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 2, b3GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qw v1 i) (get_Qw v2 i) (get_Qw v3 i) (get_Qw v4 i) (get_Qw v5 i) (get_Qw v6 i) (get_Qw v7 i) := fun i hi => by dsimp only [b3GetLW]; rw [b3LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 1 0) (SA 1 1 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b3F0.2) (fHi 0 b3F0.2),
    mk (sgn 2 1 0) (SA 2 1 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 0 b3F1.2) (fHi 0 b3F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) (blkL blk4.1 0) (blkH blk4.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P6 N6 _ (fl6 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl6 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 2 0 1) (g1 b5F1.1 0) (g2 b5F1.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P7 N7 _ (fl7 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P8 N8 _ (fl8 _)
    exact QuadraticAlgebra.ext c0 c1
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qw (ZMod M)), z = castW (fun x : ℕ => (x : ZMod M)) initB5 ^ k → z.re = sumK G k M (sgn 1 0 1) ∧ z.im = sumK G k M (sgn 2 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl7 _, fl8 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qw (ZMod M)) (fun N => qwOps (natOpsZ N)) (fun M => castW (fun z : ℕ => (z : ZMod M))) (fun N M hM => qwGood (natGoodZ hM)) 2 get_Qw initB5 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 2, b5GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qw v1 i) (get_Qw v2 i) (get_Qw v3 i) (get_Qw v4 i) (get_Qw v5 i) (get_Qw v6 i) (get_Qw v7 i) := fun i hi => by dsimp only [b5GetLW]; rw [b5LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 0 1) (SA 1 0 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mk (sgn 2 0 1) (SA 2 0 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 0 b5F1.2) (fHi 0 b5F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P9 N9 _ (fl9 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl9 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (g1 b7F0.1 0) (g2 b7F0.1 0) ∧ tPair G M96 (sgn 2 1 1) (g1 b7F1.1 0) (g2 b7F1.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castW (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P10 N10 _ (fl10 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P11 N11 _ (fl11 _)
    exact QuadraticAlgebra.ext c0 c1
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qw (ZMod M)), z = castW (fun x : ℕ => (x : ZMod M)) initB7 ^ k → z.re = sumK G k M (sgn 1 1 1) ∧ z.im = sumK G k M (sgn 2 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl10 _, fl11 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qw (ZMod M)) (fun N => qwOps (natOpsZ N)) (fun M => castW (fun z : ℕ => (z : ZMod M))) (fun N M hM => qwGood (natGoodZ hM)) 2 get_Qw initB7 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 2, b7GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qw v1 i) (get_Qw v2 i) (get_Qw v3 i) (get_Qw v4 i) (get_Qw v5 i) (get_Qw v6 i) (get_Qw v7 i) := fun i hi => by dsimp only [b7GetLW]; rw [b7LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 1 1) (SA 1 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b7F0.2) (fHi 0 b7F0.2),
    mk (sgn 2 1 1) (SA 2 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 0 b7F1.2) (fHi 0 b7F1.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 36) (hc : a.Coprime 36) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q36 lastLoV_q36))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q36 lastHiV_q36))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 36 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 36 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 36 a x - (x : ℝ) / ((36 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 12 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (36 : ℕ).totient = 12 := by decide
  have habs : ∀ k < nodes, |((36 : ℕ).totient : ℤ) * shortLoGen 36 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((36 : ℕ).totient : ℤ) * shortHiGen 36 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 36 12 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((36 : ℕ).totient : ℤ) * shortLoGen 36 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 12 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((36 : ℕ).totient : ℤ) * shortHiGen 36 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 12 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((36 : ℕ).totient : ℤ) * shortLoGen 36 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((36 : ℕ).totient : ℤ) * shortHiGen 36 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 2 1 36 37 5 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 36 B0 logBin a (4 * (start + k))) (shortHiGen 36 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 2 36 : ℝ) * A27AIntegerNode.psi 36 a (nodeX k)) := fun k hk => by
    have hs := sound18 (q := 36) (E := 37) (E0 := 5) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox18_eq 36 B0 a _).1, (shortBox18_eq 36 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q36
  exact interval_of_allLe_bound (s := 2) (shMul := 1) (q := 36) (E := 37) (E0 := 5) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q36 {a x : ℕ} (ha : a < 36) (hc : a.Coprime 36) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 36 a x - (x : ℝ) / ((36 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 36 a x - (x : ℝ) / ((36 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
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
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 0 1 0) l3 h3 → tPair G M96 (sgn 1 1 0) l4 h4 → tPair G M96 (sgn 2 1 0) l5 h5 → tPair G M96 (sgn 0 0 1) l6 h6 → tPair G M96 (sgn 1 0 1) l7 h7 → tPair G M96 (sgn 2 0 1) l8 h8 → tPair G M96 (sgn 0 1 1) l9 h9 → tPair G M96 (sgn 1 1 1) l10 h10 → tPair G M96 (sgn 2 1 1) l11 h11 →
      checkAll (buildLinTabS loLineW_q36 lastLoV_q36) (buildLinTabS hiLineW_q36 lastHiV_q36) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ = true →
      |A27AIntegerNode.psi 36 a x - (x : ℝ) / ((36 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 36 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 36 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hM96 ha hc hx10 hx11 linSpec_q36.1 linSpec_q36.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm)))) (Prod.ext ((a3.1.trans (fl3 uL).symm)) (QuadraticAlgebra.ext ((a4.1.trans (fl4 uL).symm)) ((a5.1.trans (fl5 uL).symm))))) (Prod.ext (Prod.ext ((a6.1.trans (fl6 uL).symm)) (QuadraticAlgebra.ext ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)))) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm)))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm)))) (Prod.ext ((a3.2.trans (fl3 uH).symm)) (QuadraticAlgebra.ext ((a4.2.trans (fl4 uH).symm)) ((a5.2.trans (fl5 uH).symm))))) (Prod.ext (Prod.ext ((a6.2.trans (fl6 uH).symm)) (QuadraticAlgebra.ext ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)))) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm)))))) hchk
  exact hwrap (blkL blk0.1 0) (g1 b1F0.1 0) (g1 b1F1.1 0) (blkL blk2.1 0) (g1 b3F0.1 0) (g1 b3F1.1 0) (blkL blk4.1 0) (g1 b5F0.1 0) (g1 b5F1.1 0) (blkL blk6.1 0) (g1 b7F0.1 0) (g1 b7F1.1 0) (blkH blk0.1 0) (g2 b1F0.1 0) (g2 b1F1.1 0) (blkH blk2.1 0) (g2 b3F0.1 0) (g2 b3F1.1 0) (blkH blk4.1 0) (g2 b5F0.1 0) (g2 b5F1.1 0) (blkH blk6.1 0) (g2 b7F0.1 0) (g2 b7F1.1 0) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hv

end Q36

namespace Q40

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 40
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 3 27 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 7 23 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 11 11 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 13 37 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 17 33 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 19 19 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 40 23 7 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 40 120120 [3, 7, 11, 13] 1440 457920 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 40) (t : ℝ) :
    A27ADensity.points 40 (4 * A27ALogShort.wheel) a t = A27ADensity.points 40 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 4 ∣ 40)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 40 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (40 : ℕ).totient)) (31 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 40 40 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 40 120 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 40 840 rank2Q :=
    A27AEndpointRank.extend (p := 7) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 40 9240 rank3Q :=
    A27AEndpointRank.extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 40 120120 rank4Q :=
    A27AEndpointRank.extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : A27ADensity.ErrorBound 40 120120 ((1440 : ℝ) / 120120) ((457920 : ℝ) / 120120) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [3, 7, 11, 13]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 120120)
    (by decide : (17 : ℕ).Coprime 40) (by decide +kernel : A27ADensity.Invertible 40 17) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 2042040)
    (by decide : (19 : ℕ).Coprime 40) (by decide +kernel : A27ADensity.Invertible 40 19) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 38798760)
    (by decide : (23 : ℕ).Coprime 40) (by decide +kernel : A27ADensity.Invertible 40 23) hb2
  have hW : 38798760 * 23 = 4 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (40 : ℕ).totient = 16 := by decide
  have hrho : ((1440 : ℝ) / 120120) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (40 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((457920 : ℝ) / 120120)))) ≤ (31 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 40).all fun a => !decide (a.Coprime 40) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 16) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 4 * (A27ALogShort.wheel * 16))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 40 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (40 : ℕ).totient)) (4 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 40 40 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 40 120 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 40 840 rank2Q :=
    A27AEndpointRank.extend (p := 7) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 40 9240 rank3Q :=
    A27AEndpointRank.extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 40 120120 rank4Q :=
    A27AEndpointRank.extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 40 2042040 rank5Q :=
    A27AEndpointRank.extend (p := 17) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 40 38798760 rank6Q :=
    A27AEndpointRank.extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 40 892371480 rank7Q :=
    A27AEndpointRank.extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 892371480 = 4 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 40 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 16)) (E0 := 4) (by decide) hrw ep_ok
  have hphi : (40 : ℕ).totient = 16 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 17, 9, 33, 21, 37, 29, 13, 31, 7, 39, 23, 11, 27, 19, 3]
private def dlList : List ℕ := [0, 0, 0, 15, 0, 0, 0, 9, 0, 2, 0, 12, 0, 7, 0, 0, 0, 1, 0, 14, 0, 4, 0, 11, 0, 0, 0, 13, 0, 6, 0, 8, 0, 3, 0, 0, 0, 5, 0, 10]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 4 + b % 4) % 4) + 4 * (((a / 4) % 2 + (b / 4) % 2) % 2) + 8 * ((a / 8 + b / 8) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 4 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T4 (S)))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage4 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
private def sgn (a0 a1 a2 c : ℕ) : ℤ := e4 a0 (c % 4) * e2 a1 ((c / 4) % 2) * e2 a2 (c / 8)
private theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 4) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 16) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e4 a0 (c % 4)| ≤ 1 := e4_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 4) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 8)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e4 a0 (c % 4)| * |e2 a1 ((c / 4) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e4 a0 (c % 4))]
  nlinarith [abs_nonneg (e2 a2 (c / 8)), mul_nonneg (abs_nonneg (e4 a0 (c % 4))) (abs_nonneg (e2 a1 ((c / 4) % 2)))]
private noncomputable def rowExp (c : ℕ) : ℕ := A27AMod20.er40_at c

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

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), (((x.f1 : ℕ) : ZMod M96), ⟨((x.f2 : ℕ) : ZMod M96), ((x.f3 : ℕ) : ZMod M96)⟩)), (((x.f4 : ℕ) : ZMod M96), (((x.f5 : ℕ) : ZMod M96), ⟨((x.f6 : ℕ) : ZMod M96), ((x.f7 : ℕ) : ZMod M96)⟩))), ((((x.f8 : ℕ) : ZMod M96), (((x.f9 : ℕ) : ZMod M96), ⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩)), (((x.f12 : ℕ) : ZMod M96), (((x.f13 : ℕ) : ZMod M96), ⟨((x.f14 : ℕ) : ZMod M96), ((x.f15 : ℕ) : ZMod M96)⟩))))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 y3 j : ℕ) : ℕ :=
  if j = 0 then Nat.add (Nat.add (y0) (y1)) (Nat.mul 2 (y2)) else if j = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y3)) else if j = 2 then sb (96 * nodes) (Nat.add (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y3))

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 4; let j1 := c / 4 % 2; let j2 := c / 8
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f8) (E2_invOut j2 x.f4 x.f12))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f9) (E2_invOut j2 x.f5 x.f13))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f10) (E2_invOut j2 x.f6 x.f14))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f11) (E2_invOut j2 x.f7 x.f15))) fun y3 =>
  invInner_invOut y0 y1 y2 y3 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 j : ℕ) (hj : j < 4) :
    ((invInner_invOut y0 y1 y2 y3 j : ℕ) : ZMod M96) = (stage4 (ZMod M96)).inv ((y0 : ZMod M96), ((y1 : ZMod M96), ⟨(y2 : ZMod M96), (y3 : ZMod M96)⟩)) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage4
  simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 16) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 4 < 4 := Nat.mod_lt c (by decide)
  have hj1 : c / 4 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 8 < 2 := by omega
  have hdiv2 : c / 4 / 2 = c / 8 := Nat.div_div_eq_div_mul c 4 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage4 (ZMod M96)).n = 4 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ (c % 4) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 8) <;> interval_cases (c / 4 % 2) <;> (refine Prod.ext ?_ (Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_)) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def P1 : List ℕ := [0,2,4,6,8,10,12,14]
private def N1 : List ℕ := [1,3,5,7,9,11,13,15]
private def P2 : List ℕ := [0,4,8,12]
private def N2 : List ℕ := [2,6,10,14]
private def P3 : List ℕ := [1,5,9,13]
private def N3 : List ℕ := [3,7,11,15]
private def P4 : List ℕ := [0,1,2,3,8,9,10,11]
private def N4 : List ℕ := [4,5,6,7,12,13,14,15]
private def P5 : List ℕ := [0,2,5,7,8,10,13,15]
private def N5 : List ℕ := [1,3,4,6,9,11,12,14]
private def P6 : List ℕ := [0,6,8,14]
private def N6 : List ℕ := [2,4,10,12]
private def P7 : List ℕ := [1,7,9,15]
private def N7 : List ℕ := [3,5,11,13]
private def P8 : List ℕ := [0,1,2,3,4,5,6,7]
private def N8 : List ℕ := [8,9,10,11,12,13,14,15]
private def P9 : List ℕ := [0,2,4,6,9,11,13,15]
private def N9 : List ℕ := [1,3,5,7,8,10,12,14]
private def P10 : List ℕ := [0,4,10,14]
private def N10 : List ℕ := [2,6,8,12]
private def P11 : List ℕ := [1,5,11,15]
private def N11 : List ℕ := [3,7,9,13]
private def P12 : List ℕ := [0,1,2,3,12,13,14,15]
private def N12 : List ℕ := [4,5,6,7,8,9,10,11]
private def P13 : List ℕ := [0,2,5,7,9,11,12,14]
private def N13 : List ℕ := [1,3,4,6,8,10,13,15]
private def P14 : List ℕ := [0,6,10,12]
private def N14 : List ℕ := [2,4,8,14]
private def P15 : List ℕ := [1,7,11,13]
private def N15 : List ℕ := [3,5,9,15]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 16, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.2.1 = ∑ c ∈ range 16, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.2.2.re = ∑ c ∈ range 16, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.2.im = ∑ c ∈ range 16, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 16, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.2.2.1 = ∑ c ∈ range 16, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.2.2.2.re = ∑ c ∈ range 16, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.2.2.2.im = ∑ c ∈ range 16, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 16, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).2.1.2.1 = ∑ c ∈ range 16, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).2.1.2.2.re = ∑ c ∈ range 16, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).2.1.2.2.im = ∑ c ∈ range 16, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 16, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).2.2.2.1 = ∑ c ∈ range 16, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).2.2.2.2.re = ∑ c ∈ range 16, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).2.2.2.2.im = ∑ c ∈ range 16, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage4, P15, N15, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 16 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def get_Qi (x : (ℕ × ℕ)) : ℕ → ℕ | 0 => x.1 | 1 => x.2 | _ => 0

private def initB3Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P4) (sumL r N4)
private noncomputable def initB3 : ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk3 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P5) (sumL r N5)
private noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7))
private noncomputable def initB5 : (ℕ × ℕ) := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => qiOps (natOpsZ N)) 2 get_Qi initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (natOpsZ N)) 2 get_Qi initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 1 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 1 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB9Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P12) (sumL r N12)
private noncomputable def initB9 : ℕ := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB10Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P13) (sumL r N13)
private noncomputable def initB10 : ℕ := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB11Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P14) (sumL r N14), sb (24 * len 2) (sumL r P15) (sumL r N15))
private noncomputable def initB11 : (ℕ × ℕ) := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11LW : { r : List LeafWin // r = runLW (fun N => qiOps (natOpsZ N)) 2 get_Qi initB11 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => qiOps (natOpsZ N)) 2 get_Qi initB11 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b11GetLW (i : ℕ) : LeafWin := b11LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F0 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 0 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 0 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F1 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 1 1 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 1 1 := (by conv => rhs; reduce); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q40 lastLoV_q40) fun loTab =>
  bindZ (buildLinTabS hiLineW_q40 lastHiV_q40) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨A27AMod20.Q20.fullLo_0, A27AMod20.Q20.fullLo_1, A27AMod20.Q20.fullLo_2, A27AMod20.Q20.fullLo_3, (blkL blk3.1 0), (blkL blk4.1 0), (g1 b5F0.1 0), (g1 b5F1.1 0), A27AMod20.Q20.fullLo_4, A27AMod20.Q20.fullLo_5, A27AMod20.Q20.fullLo_6, A27AMod20.Q20.fullLo_7, (blkL blk9.1 0), (blkL blk10.1 0), (g1 b11F0.1 0), (g1 b11F1.1 0)⟩ ⟨A27AMod20.Q20.fullHi_0, A27AMod20.Q20.fullHi_1, A27AMod20.Q20.fullHi_2, A27AMod20.Q20.fullHi_3, (blkH blk3.1 0), (blkH blk4.1 0), (g2 b5F0.1 0), (g2 b5F1.1 0), A27AMod20.Q20.fullHi_4, A27AMod20.Q20.fullHi_5, A27AMod20.Q20.fullHi_6, A27AMod20.Q20.fullHi_7, (blkH blk9.1 0), (blkH blk10.1 0), (g2 b11F0.1 0), (g2 b11F1.1 0)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 40 :=
  mkGroupSpec 16 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 16, res c < 40 := G.res_lt
private theorem dl_spec_all : ∀ r < 40, r.Coprime 40 → dl r < 16 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 4 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

private theorem rowExp_eq (c : ℕ) (hc : c < 16) :
    rowExp c = packed 24 n1 (fun i => count 40 B0 logBin 1 (res c) (origin + i)) := by
  exact A27AMod20.er40_packed c hc

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 16) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 40 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 16, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk



private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0) A27AMod20.Q20.fullLo_0 A27AMod20.Q20.fullHi_0 := by
  have hp0 : tPair G M96 (sgn 0 0 0) A27AMod20.Q20.fullLo_0 A27AMod20.Q20.fullHi_0 := by
    have hs := A27AMod20.Q20.tpair_0 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 0 0) (sgn 0 0 0) (fun r => ([0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block1_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0) A27AMod20.Q20.fullLo_1 A27AMod20.Q20.fullHi_1 := by
  have hp0 : tPair G M96 (sgn 1 0 0) A27AMod20.Q20.fullLo_1 A27AMod20.Q20.fullHi_1 := by
    have hs := A27AMod20.Q20.tpair_1 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 1 0) (sgn 1 0 0) (fun r => ([0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 0 0) A27AMod20.Q20.fullLo_2 A27AMod20.Q20.fullHi_2 ∧ tPair G M96 (sgn 3 0 0) A27AMod20.Q20.fullLo_3 A27AMod20.Q20.fullHi_3 := by
  have hp0 : tPair G M96 (sgn 2 0 0) A27AMod20.Q20.fullLo_2 A27AMod20.Q20.fullHi_2 := by
    have hs := A27AMod20.Q20.tpair_2 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 2 0) (sgn 2 0 0) (fun r => ([0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 3 0 0) A27AMod20.Q20.fullLo_3 A27AMod20.Q20.fullHi_3 := by
    have hs := A27AMod20.Q20.tpair_3 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 3 0) (sgn 3 0 0) (fun r => ([0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) (blkL blk3.1 0) (blkH blk3.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB3 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P4 N4 _ (fl4 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB3 blk3.1 blk3.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl4 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (blkL blk4.1 0) (blkH blk4.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P5 N5 _ (fl5 _)
    exact c0
  exact sound_S G hM96 (sgn 1 1 0) (SA 1 1 0) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl5 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 1 0) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 3 1 0) (g1 b5F1.1 0) (g2 b5F1.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P6 N6 _ (fl6 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 3 1 0) P7 N7 _ (fl7 _)
    exact QuadraticAlgebra.ext c0 c1
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (ZMod M)), z = castI (fun x : ℕ => (x : ZMod M)) initB5 ^ k → z.re = sumK G k M (sgn 2 1 0) ∧ z.im = sumK G k M (sgn 3 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl6 _, fl7 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (ZMod M)) (fun N => qiOps (natOpsZ N)) (fun M => castI (fun z : ℕ => (z : ZMod M))) (fun N M hM => qiGood (natGoodZ hM)) 2 get_Qi initB5 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 2, b5GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi v1 i) (get_Qi v2 i) (get_Qi v3 i) (get_Qi v4 i) (get_Qi v5 i) (get_Qi v6 i) (get_Qi v7 i) := fun i hi => by dsimp only [b5GetLW]; rw [b5LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 2 1 0) (SA 2 1 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mk (sgn 3 1 0) (SA 3 1 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 0 b5F1.2) (fHi 0 b5F1.2)⟩
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) A27AMod20.Q20.fullLo_4 A27AMod20.Q20.fullHi_4 := by
  have hp0 : tPair G M96 (sgn 0 0 1) A27AMod20.Q20.fullLo_4 A27AMod20.Q20.fullHi_4 := by
    have hs := A27AMod20.Q20.tpair_4 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 0 1) (sgn 0 0 1) (fun r => ([0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) A27AMod20.Q20.fullLo_5 A27AMod20.Q20.fullHi_5 := by
  have hp0 : tPair G M96 (sgn 1 0 1) A27AMod20.Q20.fullLo_5 A27AMod20.Q20.fullHi_5 := by
    have hs := A27AMod20.Q20.tpair_5 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 1 1) (sgn 1 0 1) (fun r => ([0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, -1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 0 1) A27AMod20.Q20.fullLo_6 A27AMod20.Q20.fullHi_6 ∧ tPair G M96 (sgn 3 0 1) A27AMod20.Q20.fullLo_7 A27AMod20.Q20.fullHi_7 := by
  have hp0 : tPair G M96 (sgn 2 0 1) A27AMod20.Q20.fullLo_6 A27AMod20.Q20.fullHi_6 := by
    have hs := A27AMod20.Q20.tpair_6 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 2 1) (sgn 2 0 1) (fun r => ([0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 3 0 1) A27AMod20.Q20.fullLo_7 A27AMod20.Q20.fullHi_7 := by
    have hs := A27AMod20.Q20.tpair_7 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod20.Q20.G G (by decide) (by decide) (by decide : 20 ∣ 20) (by decide : 20 ∣ 40) (A27AMod20.Q20.sgn 3 1) (sgn 3 0 1) (fun r => ([0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk9.1 0) (blkH blk9.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB9 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB9, initB9Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P12 N12 _ (fl12 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB9 blk9.1 blk9.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl12 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (blkL blk10.1 0) (blkH blk10.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB10 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1 := by
    intro M hM
    dsimp only [initB10, initB10Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P13 N13 _ (fl13 _)
    exact c0
  exact sound_S G hM96 (sgn 1 1 1) (SA 1 1 1) initB10 blk10.1 blk10.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl13 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 1 1) (g1 b11F0.1 0) (g2 b11F0.1 0) ∧ tPair G M96 (sgn 3 1 1) (g1 b11F1.1 0) (g2 b11F1.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB11 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2 := by
    intro M hM
    dsimp only [initB11, initB11Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P14 N14 _ (fl14 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P15 N15 _ (fl15 _)
    exact QuadraticAlgebra.ext c0 c1
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (ZMod M)), z = castI (fun x : ℕ => (x : ZMod M)) initB11 ^ k → z.re = sumK G k M (sgn 2 1 1) ∧ z.im = sumK G k M (sgn 3 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl14 _, fl15 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Qi (ZMod M)) (fun N => qiOps (natOpsZ N)) (fun M => castI (fun z : ℕ => (z : ZMod M))) (fun N M hM => qiGood (natGoodZ hM)) 2 get_Qi initB11 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 2, b11GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Qi v1 i) (get_Qi v2 i) (get_Qi v3 i) (get_Qi v4 i) (get_Qi v5 i) (get_Qi v6 i) (get_Qi v7 i) := fun i hi => by dsimp only [b11GetLW]; rw [b11LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 2 1 1) (SA 2 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b11F0.2) (fHi 0 b11F0.2),
    mk (sgn 3 1 1) (SA 3 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 0 b11F1.2) (fHi 0 b11F1.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 40) (hc : a.Coprime 40) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q40 lastLoV_q40))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q40 lastHiV_q40))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 40 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 40 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 40 a x - (x : ℝ) / ((40 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 16 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (40 : ℕ).totient = 16 := by decide
  have habs : ∀ k < nodes, |((40 : ℕ).totient : ℤ) * shortLoGen 40 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((40 : ℕ).totient : ℤ) * shortHiGen 40 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 40 16 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((40 : ℕ).totient : ℤ) * shortLoGen 40 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 16 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((40 : ℕ).totient : ℤ) * shortHiGen 40 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 16 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((40 : ℕ).totient : ℤ) * shortLoGen 40 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((40 : ℕ).totient : ℤ) * shortHiGen 40 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 2 1 40 31 4 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 40 B0 logBin a (4 * (start + k))) (shortHiGen 40 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 2 40 : ℝ) * A27AIntegerNode.psi 40 a (nodeX k)) := fun k hk => by
    have hs := sound18 (q := 40) (E := 31) (E0 := 4) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox18_eq 40 B0 a _).1, (shortBox18_eq 40 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q40
  exact interval_of_allLe_bound (s := 2) (shMul := 1) (q := 40) (E := 31) (E0 := 4) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q40 {a x : ℕ} (ha : a < 40) (hc : a.Coprime 40) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 40 a x - (x : ℝ) / ((40 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 40 a x - (x : ℝ) / ((40 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  have hb1 := block1_sound hM96
  obtain ⟨hb2, hb3⟩ := block2_sound hM96
  have hb4 := block3_sound hM96
  have hb5 := block4_sound hM96
  obtain ⟨hb6, hb7⟩ := block5_sound hM96
  have hb8 := block6_sound hM96
  have hb9 := block7_sound hM96
  obtain ⟨hb10, hb11⟩ := block8_sound hM96
  have hb12 := block9_sound hM96
  have hb13 := block10_sound hM96
  obtain ⟨hb14, hb15⟩ := block11_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 0 1 0) l4 h4 → tPair G M96 (sgn 1 1 0) l5 h5 → tPair G M96 (sgn 2 1 0) l6 h6 → tPair G M96 (sgn 3 1 0) l7 h7 → tPair G M96 (sgn 0 0 1) l8 h8 → tPair G M96 (sgn 1 0 1) l9 h9 → tPair G M96 (sgn 2 0 1) l10 h10 → tPair G M96 (sgn 3 0 1) l11 h11 → tPair G M96 (sgn 0 1 1) l12 h12 → tPair G M96 (sgn 1 1 1) l13 h13 → tPair G M96 (sgn 2 1 1) l14 h14 → tPair G M96 (sgn 3 1 1) l15 h15 →
      checkAll (buildLinTabS loLineW_q40 lastLoV_q40) (buildLinTabS hiLineW_q40 lastHiV_q40) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ = true →
      |A27AIntegerNode.psi 40 a x - (x : ℝ) / ((40 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 40 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 40 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ hM96 ha hc hx10 hx11 linSpec_q40.1 linSpec_q40.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (Prod.ext ((a1.1.trans (fl1 uL).symm)) (QuadraticAlgebra.ext ((a2.1.trans (fl2 uL).symm)) ((a3.1.trans (fl3 uL).symm))))) (Prod.ext ((a4.1.trans (fl4 uL).symm)) (Prod.ext ((a5.1.trans (fl5 uL).symm)) (QuadraticAlgebra.ext ((a6.1.trans (fl6 uL).symm)) ((a7.1.trans (fl7 uL).symm)))))) (Prod.ext (Prod.ext ((a8.1.trans (fl8 uL).symm)) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))))) (Prod.ext ((a12.1.trans (fl12 uL).symm)) (Prod.ext ((a13.1.trans (fl13 uL).symm)) (QuadraticAlgebra.ext ((a14.1.trans (fl14 uL).symm)) ((a15.1.trans (fl15 uL).symm))))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (Prod.ext ((a1.2.trans (fl1 uH).symm)) (QuadraticAlgebra.ext ((a2.2.trans (fl2 uH).symm)) ((a3.2.trans (fl3 uH).symm))))) (Prod.ext ((a4.2.trans (fl4 uH).symm)) (Prod.ext ((a5.2.trans (fl5 uH).symm)) (QuadraticAlgebra.ext ((a6.2.trans (fl6 uH).symm)) ((a7.2.trans (fl7 uH).symm)))))) (Prod.ext (Prod.ext ((a8.2.trans (fl8 uH).symm)) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))))) (Prod.ext ((a12.2.trans (fl12 uH).symm)) (Prod.ext ((a13.2.trans (fl13 uH).symm)) (QuadraticAlgebra.ext ((a14.2.trans (fl14 uH).symm)) ((a15.2.trans (fl15 uH).symm))))))) hchk
  exact hwrap A27AMod20.Q20.fullLo_0 A27AMod20.Q20.fullLo_1 A27AMod20.Q20.fullLo_2 A27AMod20.Q20.fullLo_3 (blkL blk3.1 0) (blkL blk4.1 0) (g1 b5F0.1 0) (g1 b5F1.1 0) A27AMod20.Q20.fullLo_4 A27AMod20.Q20.fullLo_5 A27AMod20.Q20.fullLo_6 A27AMod20.Q20.fullLo_7 (blkL blk9.1 0) (blkL blk10.1 0) (g1 b11F0.1 0) (g1 b11F1.1 0) A27AMod20.Q20.fullHi_0 A27AMod20.Q20.fullHi_1 A27AMod20.Q20.fullHi_2 A27AMod20.Q20.fullHi_3 (blkH blk3.1 0) (blkH blk4.1 0) (g2 b5F0.1 0) (g2 b5F1.1 0) A27AMod20.Q20.fullHi_4 A27AMod20.Q20.fullHi_5 A27AMod20.Q20.fullHi_6 A27AMod20.Q20.fullHi_7 (blkH blk9.1 0) (blkH blk10.1 0) (g2 b11F0.1 0) (g2 b11F1.1 0) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hv

end Q40

theorem bound_q36 {a x : ℕ} (ha : a < 36) (hc : a.Coprime 36) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 36 a x - (x : ℝ) / ((36 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q36.bound_q36 ha hc hx10 hx11

theorem bound_q40 {a x : ℕ} (ha : a < 40) (hc : a.Coprime 40) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 40 a x - (x : ℝ) / ((40 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q40.bound_q40 ha hc hx10 hx11

end
end A27AMod3640
