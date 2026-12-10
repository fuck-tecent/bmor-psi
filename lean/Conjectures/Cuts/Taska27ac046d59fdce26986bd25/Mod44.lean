import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.BanksA
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D07
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist20.Base
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D02
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D03
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D04
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D05

namespace A27AMod44
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale17Edges A27AModCommon A27AHist17

noncomputable section
deriving instance DecidableEq for LeafWin
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q44 : ℕ := A27AModData.loLineW_q44
private def hiLineW_q44 : ℕ := A27AModData.hiLineW_q44
private def lastLoV_q44 : ℕ := 77371244716472293765346108
private def lastHiV_q44 : ℕ := 77371244718754223802447456

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkLast_ok : chkLastS 1 1 30 10 20 regW39 lastLoV_q44 lastHiV_q44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 30 10 20 regW39 loLineW_q44 hiLineW_q44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 30 10 20 regW39 loLineW_q44 hiLineW_q44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 30 10 20 regW39 loLineW_q44 hiLineW_q44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 30 10 20 regW39 loLineW_q44 hiLineW_q44 = true := by decide +kernel

private theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 30 10 20 regW39 loLineW_q44 hiLineW_q44 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q44 : LinSpec 44 30 10 loLineW_q44 hiLineW_q44 lastLoV_q44 lastHiV_q44 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 44) (qMulV := 1) (cMulV := 1) (E := 30) (E0 := 10) (phi := 20)
    (regW := regW39) (loLineW := loLineW_q44) (hiLineW := hiLineW_q44) (lastLoV := lastLoV_q44) (lastHiV := lastHiV_q44)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

namespace Q44

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 44
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 3 15 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 5 9 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 7 19 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 23 23 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 13 17 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 17 13 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 44 19 7 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 44 106260 [3, 5, 7, 23] 1056 394152 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 44) (t : ℝ) :
    A27ADensity.points 44 (2 * A27ALogShort.wheel) a t = A27ADensity.points 44 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 2 ∣ 44)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 44 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (44 : ℕ).totient)) (30 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 44 44 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 44 132 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 44 660 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 44 4620 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 44 106260 rank4Q :=
    A27AEndpointRank.extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : A27ADensity.ErrorBound 44 106260 ((1056 : ℝ) / 106260) ((394152 : ℝ) / 106260) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [3, 5, 7, 23]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 106260)
    (by decide : (13 : ℕ).Coprime 44) (by decide +kernel : A27ADensity.Invertible 44 13) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 1381380)
    (by decide : (17 : ℕ).Coprime 44) (by decide +kernel : A27ADensity.Invertible 44 17) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 23483460)
    (by decide : (19 : ℕ).Coprime 44) (by decide +kernel : A27ADensity.Invertible 44 19) hb2
  have hW : 23483460 * 19 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (44 : ℕ).totient = 20 := by decide
  have hrho : ((1056 : ℝ) / 106260) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (44 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((394152 : ℝ) / 106260)))) ≤ (30 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 44).all fun a => !decide (a.Coprime 44) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 20) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 10 * (A27ALogShort.wheel * 20))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 44 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (44 : ℕ).totient)) (10 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 44 44 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 44 132 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 44 660 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 44 4620 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 44 106260 rank4Q :=
    A27AEndpointRank.extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 44 1381380 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 44 23483460 rank6Q :=
    A27AEndpointRank.extend (p := 17) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 44 446185740 rank7Q :=
    A27AEndpointRank.extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 446185740 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 44 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 20)) (E0 := 10) (by decide) hrw ep_ok
  have hphi : (44 : ℕ).totient = 20 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 37, 5, 9, 25, 21, 29, 17, 13, 41, 23, 15, 27, 31, 3, 43, 7, 39, 35, 19]
private def dlList : List ℕ := [0, 0, 0, 14, 0, 2, 0, 16, 0, 3, 0, 0, 0, 8, 0, 11, 0, 7, 0, 19, 0, 5, 0, 10, 0, 4, 0, 12, 0, 6, 0, 13, 0, 0, 0, 18, 0, 1, 0, 17, 0, 9, 0, 15]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 5 + b % 5) % 5) + 5 * (((a / 5) % 2 + (b / 5) % 2) % 2) + 10 * ((a / 10 + b / 10) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 5 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T5 (S)))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage5 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
private def sgn (a0 a1 a2 c : ℕ) : ℤ := e5 a0 (c % 5) * e2 a1 ((c / 5) % 2) * e2 a2 (c / 10)
private theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 5) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 20) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e5 a0 (c % 5)| ≤ 1 := e5_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 5) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 10)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e5 a0 (c % 5)| * |e2 a1 ((c / 5) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e5 a0 (c % 5))]
  nlinarith [abs_nonneg (e2 a2 (c / 10)), mul_nonneg (abs_nonneg (e5 a0 (c % 5))) (abs_nonneg (e2 a1 ((c / 5) % 2)))]
private def slotIdx : List ℕ := [0, 16, 2, 4, 11, 9, 13, 7, 5, 18, 10, 6, 12, 14, 1, 19, 3, 17, 15, 8]
private abbrev E_44 (u : ℕ) := { x : ℕ // x = expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er0 : E_44 0 := by refine ⟨?v, haveI _x : ?v = expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er1 : E_44 16 := by refine ⟨?v, haveI _x : ?v = expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er2 : E_44 2 := by refine ⟨?v, haveI _x : ?v = expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er3 : E_44 4 := by refine ⟨?v, haveI _x : ?v = expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er4 : E_44 11 := by refine ⟨?v, haveI _x : ?v = expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er5 : E_44 9 := by refine ⟨?v, haveI _x : ?v = expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er6 : E_44 13 := by refine ⟨?v, haveI _x : ?v = expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er7 : E_44 7 := by refine ⟨?v, haveI _x : ?v = expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er8 : E_44 5 := by refine ⟨?v, haveI _x : ?v = expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er9 : E_44 18 := by refine ⟨?v, haveI _x : ?v = expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er10 : E_44 10 := by refine ⟨?v, haveI _x : ?v = expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er11 : E_44 6 := by refine ⟨?v, haveI _x : ?v = expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er12 : E_44 12 := by refine ⟨?v, haveI _x : ?v = expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er13 : E_44 14 := by refine ⟨?v, haveI _x : ?v = expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er14 : E_44 1 := by refine ⟨?v, haveI _x : ?v = expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er15 : E_44 19 := by refine ⟨?v, haveI _x : ?v = expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er16 : E_44 3 := by refine ⟨?v, haveI _x : ?v = expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er17 : E_44 17 := by refine ⟨?v, haveI _x : ?v = expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er18 : E_44 15 := by refine ⟨?v, haveI _x : ?v = expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er19 : E_44 8 := by refine ⟨?v, haveI _x : ?v = expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 20 → rowExp c = expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | _ + 20, h => absurd h (by omega)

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

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), ⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96), ((x.f3 : ℕ) : ZMod M96), ((x.f4 : ℕ) : ZMod M96)⟩), (((x.f5 : ℕ) : ZMod M96), ⟨((x.f6 : ℕ) : ZMod M96), ((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96), ((x.f9 : ℕ) : ZMod M96)⟩)), ((((x.f10 : ℕ) : ZMod M96), ⟨((x.f11 : ℕ) : ZMod M96), ((x.f12 : ℕ) : ZMod M96), ((x.f13 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96)⟩), (((x.f15 : ℕ) : ZMod M96), ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96), ((x.f18 : ℕ) : ZMod M96), ((x.f19 : ℕ) : ZMod M96)⟩)))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 y3 y4 j : ℕ) : ℕ :=
  bindZ (Nat.add (Nat.add (y1) (y2)) (Nat.add (y3) (y4))) fun A => if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y1))) (A) else if j = 1 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y2))) (A) else if j = 2 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y3))) (A) else if j = 3 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 5 (y4))) (A) else sb (96 * nodes) (y0) (A)

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 5; let j1 := c / 5 % 2; let j2 := c / 10
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f10) (E2_invOut j2 x.f5 x.f15))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f11) (E2_invOut j2 x.f6 x.f16))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f12) (E2_invOut j2 x.f7 x.f17))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f13) (E2_invOut j2 x.f8 x.f18))) fun y3 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f4 x.f14) (E2_invOut j2 x.f9 x.f19))) fun y4 =>
  invInner_invOut y0 y1 y2 y3 y4 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 j : ℕ) (hj : j < 5) :
    ((invInner_invOut y0 y1 y2 y3 y4 j : ℕ) : ZMod M96) = (stage5 (ZMod M96)).inv ((y0 : ZMod M96), ⟨(y1 : ZMod M96), (y2 : ZMod M96), (y3 : ZMod M96), (y4 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage5
  simp only [bindZ_eq, hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96] <;> ring

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 20) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 5 < 5 := Nat.mod_lt c (by decide)
  have hj1 : c / 5 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 10 < 2 := by omega
  have hdiv2 : c / 5 / 2 = c / 10 := Nat.div_div_eq_div_mul c 5 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage5 (ZMod M96)).n = 5 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ (c % 5) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 10) <;> interval_cases (c / 5 % 2) <;> (refine Prod.ext ?_ (Cyc5.ext ?_ ?_ ?_ ?_) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
private def P1 : List ℕ := [0,5,10,15]
private def N1 : List ℕ := [4,9,14,19]
private def P2 : List ℕ := [1,6,11,16]
private def N2 : List ℕ := [4,9,14,19]
private def P3 : List ℕ := [2,7,12,17]
private def N3 : List ℕ := [4,9,14,19]
private def P4 : List ℕ := [3,8,13,18]
private def N4 : List ℕ := [4,9,14,19]
private def P5 : List ℕ := [0,1,2,3,4,10,11,12,13,14]
private def N5 : List ℕ := [5,6,7,8,9,15,16,17,18,19]
private def P6 : List ℕ := [0,9,10,19]
private def N6 : List ℕ := [4,5,14,15]
private def P7 : List ℕ := [1,9,11,19]
private def N7 : List ℕ := [4,6,14,16]
private def P8 : List ℕ := [2,9,12,19]
private def N8 : List ℕ := [4,7,14,17]
private def P9 : List ℕ := [3,9,13,19]
private def N9 : List ℕ := [4,8,14,18]
private def P10 : List ℕ := [0,1,2,3,4,5,6,7,8,9]
private def N10 : List ℕ := [10,11,12,13,14,15,16,17,18,19]
private def P11 : List ℕ := [0,5,14,19]
private def N11 : List ℕ := [4,9,10,15]
private def P12 : List ℕ := [1,6,14,19]
private def N12 : List ℕ := [4,9,11,16]
private def P13 : List ℕ := [2,7,14,19]
private def N13 : List ℕ := [4,9,12,17]
private def P14 : List ℕ := [3,8,14,19]
private def N14 : List ℕ := [4,9,13,18]
private def P15 : List ℕ := [0,1,2,3,4,15,16,17,18,19]
private def N15 : List ℕ := [5,6,7,8,9,10,11,12,13,14]
private def P16 : List ℕ := [0,9,14,15]
private def N16 : List ℕ := [4,5,10,19]
private def P17 : List ℕ := [1,9,14,16]
private def N17 : List ℕ := [4,6,11,19]
private def P18 : List ℕ := [2,9,14,17]
private def N18 : List ℕ := [4,7,12,19]
private def P19 : List ℕ := [3,9,14,18]
private def N19 : List ℕ := [4,8,13,19]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 20, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.2.c0 = ∑ c ∈ range 20, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.2.c1 = ∑ c ∈ range 20, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.c2 = ∑ c ∈ range 20, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.c3 = ∑ c ∈ range 20, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 20, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.2.2.c0 = ∑ c ∈ range 20, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.2.2.c1 = ∑ c ∈ range 20, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.2.2.c2 = ∑ c ∈ range 20, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.2.2.c3 = ∑ c ∈ range 20, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 20, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).2.1.2.c0 = ∑ c ∈ range 20, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).2.1.2.c1 = ∑ c ∈ range 20, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).2.1.2.c2 = ∑ c ∈ range 20, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).2.1.2.c3 = ∑ c ∈ range 20, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 20, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).2.2.2.c0 = ∑ c ∈ range 20, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).2.2.2.c1 = ∑ c ∈ range 20, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).2.2.2.c2 = ∑ c ∈ range 20, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).2.2.2.c3 = ∑ c ∈ range 20, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage5, P19, N19, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 20 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def get_Cyc5 (x : X4T ℕ) : ℕ → ℕ | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2 | _ => 0

private def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
private noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk0 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB1Fn (r : ℕ → ℕ) : X4T ℕ := (sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2), sb (24 * len 2) (sumL r P3) (sumL r N3), sb (24 * len 2) (sumL r P4) (sumL r N4))
private noncomputable def initB1 : X4T ℕ := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1LW : { r : List LeafWin // r = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB1 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1GetLW (i : ℕ) : LeafWin := b1LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F0 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F1 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB2Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P5) (sumL r N5)
private noncomputable def initB2 : ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk2 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB3Fn (r : ℕ → ℕ) : X4T ℕ := (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8), sb (24 * len 2) (sumL r P9) (sumL r N9))
private noncomputable def initB3 : X4T ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3LW : { r : List LeafWin // r = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB3 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3GetLW (i : ℕ) : LeafWin := b3LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F0 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F1 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P10) (sumL r N10)
private noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : X4T ℕ := (sb (24 * len 2) (sumL r P11) (sumL r N11), sb (24 * len 2) (sumL r P12) (sumL r N12), sb (24 * len 2) (sumL r P13) (sumL r N13), sb (24 * len 2) (sumL r P14) (sumL r N14))
private noncomputable def initB5 : X4T ℕ := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P15) (sumL r N15)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : X4T ℕ := (sb (24 * len 2) (sumL r P16) (sumL r N16), sb (24 * len 2) (sumL r P17) (sumL r N17), sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19))
private noncomputable def initB7 : X4T ℕ := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7LW : { r : List LeafWin // r = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB7 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q5Ops (natOpsZ N)) 4 get_Cyc5 initB7 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7GetLW (i : ℕ) : LeafWin := b7LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F0 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F1 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q44 lastLoV_q44) fun loTab =>
  bindZ (buildLinTabS hiLineW_q44 lastHiV_q44) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (g1 b1F0.1 0), (g1 b1F0.1 1), (g1 b1F1.1 0), (g1 b1F1.1 1), (blkL blk2.1 0), (g1 b3F0.1 0), (g1 b3F0.1 1), (g1 b3F1.1 0), (g1 b3F1.1 1), (blkL blk4.1 0), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F1.1 0), (g1 b5F1.1 1), (blkL blk6.1 0), (g1 b7F0.1 0), (g1 b7F0.1 1), (g1 b7F1.1 0), (g1 b7F1.1 1)⟩ ⟨(blkH blk0.1 0), (g2 b1F0.1 0), (g2 b1F0.1 1), (g2 b1F1.1 0), (g2 b1F1.1 1), (blkH blk2.1 0), (g2 b3F0.1 0), (g2 b3F0.1 1), (g2 b3F1.1 0), (g2 b3F1.1 1), (blkH blk4.1 0), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F1.1 0), (g2 b5F1.1 1), (blkH blk6.1 0), (g2 b7F0.1 0), (g2 b7F0.1 1), (g2 b7F1.1 0), (g2 b7F1.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 44 :=
  mkGroupSpec 20 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 20, res c < 44 := G.res_lt
private theorem dl_spec_all : ∀ r < 44, r.Coprime 44 → dl r < 20 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 5 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 20) :
    rowExp c = packed 24 n1 (fun i => count 44 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 20 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsA.length ∧ unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 6 20 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowA_eq_packed (slotIdx.getD c 0) 44 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q44 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 20) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 44 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 20, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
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
    tPair G M96 (sgn 1 0 0) (g1 b1F0.1 0) (g2 b1F0.1 0) ∧ tPair G M96 (sgn 2 0 0) (g1 b1F0.1 1) (g2 b1F0.1 1) ∧ tPair G M96 (sgn 3 0 0) (g1 b1F1.1 0) (g2 b1F1.1 0) ∧ tPair G M96 (sgn 4 0 0) (g1 b1F1.1 1) (g2 b1F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast5 (fun x : ℕ => (x : ZMod M)) initB1 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2 := by
    intro M hM
    dsimp only [initB1, initB1Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0) P1 N1 _ (fl1 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0) P2 N2 _ (fl2 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 0 0) P3 N3 _ (fl3 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 0 0) P4 N4 _ (fl4 _)
    exact Cyc5.ext c0 c1 c2 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc5 (ZMod M)), z = cast5 (fun x : ℕ => (x : ZMod M)) initB1 ^ k → z.c0 = sumK G k M (sgn 1 0 0) ∧ z.c1 = sumK G k M (sgn 2 0 0) ∧ z.c2 = sumK G k M (sgn 3 0 0) ∧ z.c3 = sumK G k M (sgn 4 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl1 _, fl2 _, fl3 _, fl4 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc5 (ZMod M)) (fun N => q5Ops (natOpsZ N)) (fun M => cast5 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q5Good (natGoodZ hM)) 4 get_Cyc5 initB1 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b1GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc5 v1 i) (get_Cyc5 v2 i) (get_Cyc5 v3 i) (get_Cyc5 v4 i) (get_Cyc5 v5 i) (get_Cyc5 v6 i) (get_Cyc5 v7 i) := fun i hi => by dsimp only [b1GetLW]; rw [b1LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 0 0) (SA 1 0 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b1F0.2) (fHi 0 b1F0.2),
    mk (sgn 2 0 0) (SA 2 0 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b1F0.2) (fHi 1 b1F0.2),
    mk (sgn 3 0 0) (SA 3 0 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b1F1.2) (fHi 0 b1F1.2),
    mk (sgn 4 0 0) (SA 4 0 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b1F1.2) (fHi 1 b1F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) (blkL blk2.1 0) (blkH blk2.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB2 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P5 N5 _ (fl5 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB2 blk2.1 blk2.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl5 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (g1 b3F0.1 0) (g2 b3F0.1 0) ∧ tPair G M96 (sgn 2 1 0) (g1 b3F0.1 1) (g2 b3F0.1 1) ∧ tPair G M96 (sgn 3 1 0) (g1 b3F1.1 0) (g2 b3F1.1 0) ∧ tPair G M96 (sgn 4 1 0) (g1 b3F1.1 1) (g2 b3F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast5 (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P6 N6 _ (fl6 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P7 N7 _ (fl7 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 1 0) P8 N8 _ (fl8 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 1 0) P9 N9 _ (fl9 _)
    exact Cyc5.ext c0 c1 c2 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc5 (ZMod M)), z = cast5 (fun x : ℕ => (x : ZMod M)) initB3 ^ k → z.c0 = sumK G k M (sgn 1 1 0) ∧ z.c1 = sumK G k M (sgn 2 1 0) ∧ z.c2 = sumK G k M (sgn 3 1 0) ∧ z.c3 = sumK G k M (sgn 4 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl6 _, fl7 _, fl8 _, fl9 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc5 (ZMod M)) (fun N => q5Ops (natOpsZ N)) (fun M => cast5 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q5Good (natGoodZ hM)) 4 get_Cyc5 initB3 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b3GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc5 v1 i) (get_Cyc5 v2 i) (get_Cyc5 v3 i) (get_Cyc5 v4 i) (get_Cyc5 v5 i) (get_Cyc5 v6 i) (get_Cyc5 v7 i) := fun i hi => by dsimp only [b3GetLW]; rw [b3LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 1 0) (SA 1 1 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b3F0.2) (fHi 0 b3F0.2),
    mk (sgn 2 1 0) (SA 2 1 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b3F0.2) (fHi 1 b3F0.2),
    mk (sgn 3 1 0) (SA 3 1 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b3F1.2) (fHi 0 b3F1.2),
    mk (sgn 4 1 0) (SA 4 1 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b3F1.2) (fHi 1 b3F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) (blkL blk4.1 0) (blkH blk4.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P10 N10 _ (fl10 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl10 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 2 0 1) (g1 b5F0.1 1) (g2 b5F0.1 1) ∧ tPair G M96 (sgn 3 0 1) (g1 b5F1.1 0) (g2 b5F1.1 0) ∧ tPair G M96 (sgn 4 0 1) (g1 b5F1.1 1) (g2 b5F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast5 (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P11 N11 _ (fl11 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P12 N12 _ (fl12 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 0 1) P13 N13 _ (fl13 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 0 1) P14 N14 _ (fl14 _)
    exact Cyc5.ext c0 c1 c2 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc5 (ZMod M)), z = cast5 (fun x : ℕ => (x : ZMod M)) initB5 ^ k → z.c0 = sumK G k M (sgn 1 0 1) ∧ z.c1 = sumK G k M (sgn 2 0 1) ∧ z.c2 = sumK G k M (sgn 3 0 1) ∧ z.c3 = sumK G k M (sgn 4 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl11 _, fl12 _, fl13 _, fl14 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc5 (ZMod M)) (fun N => q5Ops (natOpsZ N)) (fun M => cast5 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q5Good (natGoodZ hM)) 4 get_Cyc5 initB5 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b5GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc5 v1 i) (get_Cyc5 v2 i) (get_Cyc5 v3 i) (get_Cyc5 v4 i) (get_Cyc5 v5 i) (get_Cyc5 v6 i) (get_Cyc5 v7 i) := fun i hi => by dsimp only [b5GetLW]; rw [b5LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 0 1) (SA 1 0 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mk (sgn 2 0 1) (SA 2 0 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b5F0.2) (fHi 1 b5F0.2),
    mk (sgn 3 0 1) (SA 3 0 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b5F1.2) (fHi 0 b5F1.2),
    mk (sgn 4 0 1) (SA 4 0 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b5F1.2) (fHi 1 b5F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P15 N15 _ (fl15 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl15 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (g1 b7F0.1 0) (g2 b7F0.1 0) ∧ tPair G M96 (sgn 2 1 1) (g1 b7F0.1 1) (g2 b7F0.1 1) ∧ tPair G M96 (sgn 3 1 1) (g1 b7F1.1 0) (g2 b7F1.1 0) ∧ tPair G M96 (sgn 4 1 1) (g1 b7F1.1 1) (g2 b7F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast5 (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P16 N16 _ (fl16 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P17 N17 _ (fl17 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P18 N18 _ (fl18 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 1 1) P19 N19 _ (fl19 _)
    exact Cyc5.ext c0 c1 c2 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc5 (ZMod M)), z = cast5 (fun x : ℕ => (x : ZMod M)) initB7 ^ k → z.c0 = sumK G k M (sgn 1 1 1) ∧ z.c1 = sumK G k M (sgn 2 1 1) ∧ z.c2 = sumK G k M (sgn 3 1 1) ∧ z.c3 = sumK G k M (sgn 4 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl16 _, fl17 _, fl18 _, fl19 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc5 (ZMod M)) (fun N => q5Ops (natOpsZ N)) (fun M => cast5 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q5Good (natGoodZ hM)) 4 get_Cyc5 initB7 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b7GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc5 v1 i) (get_Cyc5 v2 i) (get_Cyc5 v3 i) (get_Cyc5 v4 i) (get_Cyc5 v5 i) (get_Cyc5 v6 i) (get_Cyc5 v7 i) := fun i hi => by dsimp only [b7GetLW]; rw [b7LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 1 1 1) (SA 1 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b7F0.2) (fHi 0 b7F0.2),
    mk (sgn 2 1 1) (SA 2 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b7F0.2) (fHi 1 b7F0.2),
    mk (sgn 3 1 1) (SA 3 1 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b7F1.2) (fHi 0 b7F1.2),
    mk (sgn 4 1 1) (SA 4 1 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b7F1.2) (fHi 1 b7F1.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 44) (hc : a.Coprime 44) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q44 lastLoV_q44))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q44 lastHiV_q44))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 44 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 44 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 44 a x - (x : ℝ) / ((44 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 20 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (44 : ℕ).totient = 20 := by decide
  have habs : ∀ k < nodes, |((44 : ℕ).totient : ℤ) * shortLoGen 44 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((44 : ℕ).totient : ℤ) * shortHiGen 44 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 44 20 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((44 : ℕ).totient : ℤ) * shortLoGen 44 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 20 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((44 : ℕ).totient : ℤ) * shortHiGen 44 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 20 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((44 : ℕ).totient : ℤ) * shortLoGen 44 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((44 : ℕ).totient : ℤ) * shortHiGen 44 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 1 44 30 10 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 44 B0 logBin a (4 * (start + k))) (shortHiGen 44 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 44 : ℝ) * A27AIntegerNode.psi 44 a (nodeX k)) := fun k hk => by
    have hs := sound17 (q := 44) (E := 30) (E0 := 10) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox17_eq 44 B0 a _).1, (shortBox17_eq 44 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q44
  exact interval_of_allLe_bound (s := 1) (shMul := 1) (q := 44) (E := 30) (E0 := 10) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q44 {a x : ℕ} (ha : a < 44) (hc : a.Coprime 44) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 44 a x - (x : ℝ) / ((44 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 44 a x - (x : ℝ) / ((44 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2, hb3, hb4⟩ := block1_sound hM96
  have hb5 := block2_sound hM96
  obtain ⟨hb6, hb7, hb8, hb9⟩ := block3_sound hM96
  have hb10 := block4_sound hM96
  obtain ⟨hb11, hb12, hb13, hb14⟩ := block5_sound hM96
  have hb15 := block6_sound hM96
  obtain ⟨hb16, hb17, hb18, hb19⟩ := block7_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 4 0 0) l4 h4 → tPair G M96 (sgn 0 1 0) l5 h5 → tPair G M96 (sgn 1 1 0) l6 h6 → tPair G M96 (sgn 2 1 0) l7 h7 → tPair G M96 (sgn 3 1 0) l8 h8 → tPair G M96 (sgn 4 1 0) l9 h9 → tPair G M96 (sgn 0 0 1) l10 h10 → tPair G M96 (sgn 1 0 1) l11 h11 → tPair G M96 (sgn 2 0 1) l12 h12 → tPair G M96 (sgn 3 0 1) l13 h13 → tPair G M96 (sgn 4 0 1) l14 h14 → tPair G M96 (sgn 0 1 1) l15 h15 → tPair G M96 (sgn 1 1 1) l16 h16 → tPair G M96 (sgn 2 1 1) l17 h17 → tPair G M96 (sgn 3 1 1) l18 h18 → tPair G M96 (sgn 4 1 1) l19 h19 →
      checkAll (buildLinTabS loLineW_q44 lastLoV_q44) (buildLinTabS hiLineW_q44 lastHiV_q44) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ = true →
      |A27AIntegerNode.psi 44 a x - (x : ℝ) / ((44 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 44 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 44 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ hM96 ha hc hx10 hx11 linSpec_q44.1 linSpec_q44.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (Cyc5.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm)) ((a3.1.trans (fl3 uL).symm)) ((a4.1.trans (fl4 uL).symm)))) (Prod.ext ((a5.1.trans (fl5 uL).symm)) (Cyc5.ext ((a6.1.trans (fl6 uL).symm)) ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)) ((a9.1.trans (fl9 uL).symm))))) (Prod.ext (Prod.ext ((a10.1.trans (fl10 uL).symm)) (Cyc5.ext ((a11.1.trans (fl11 uL).symm)) ((a12.1.trans (fl12 uL).symm)) ((a13.1.trans (fl13 uL).symm)) ((a14.1.trans (fl14 uL).symm)))) (Prod.ext ((a15.1.trans (fl15 uL).symm)) (Cyc5.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm)) ((a18.1.trans (fl18 uL).symm)) ((a19.1.trans (fl19 uL).symm)))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (Cyc5.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm)) ((a3.2.trans (fl3 uH).symm)) ((a4.2.trans (fl4 uH).symm)))) (Prod.ext ((a5.2.trans (fl5 uH).symm)) (Cyc5.ext ((a6.2.trans (fl6 uH).symm)) ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)) ((a9.2.trans (fl9 uH).symm))))) (Prod.ext (Prod.ext ((a10.2.trans (fl10 uH).symm)) (Cyc5.ext ((a11.2.trans (fl11 uH).symm)) ((a12.2.trans (fl12 uH).symm)) ((a13.2.trans (fl13 uH).symm)) ((a14.2.trans (fl14 uH).symm)))) (Prod.ext ((a15.2.trans (fl15 uH).symm)) (Cyc5.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm)) ((a18.2.trans (fl18 uH).symm)) ((a19.2.trans (fl19 uH).symm)))))) hchk
  exact hwrap (blkL blk0.1 0) (g1 b1F0.1 0) (g1 b1F0.1 1) (g1 b1F1.1 0) (g1 b1F1.1 1) (blkL blk2.1 0) (g1 b3F0.1 0) (g1 b3F0.1 1) (g1 b3F1.1 0) (g1 b3F1.1 1) (blkL blk4.1 0) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F1.1 0) (g1 b5F1.1 1) (blkL blk6.1 0) (g1 b7F0.1 0) (g1 b7F0.1 1) (g1 b7F1.1 0) (g1 b7F1.1 1) (blkH blk0.1 0) (g2 b1F0.1 0) (g2 b1F0.1 1) (g2 b1F1.1 0) (g2 b1F1.1 1) (blkH blk2.1 0) (g2 b3F0.1 0) (g2 b3F0.1 1) (g2 b3F1.1 0) (g2 b3F1.1 1) (blkH blk4.1 0) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F1.1 0) (g2 b5F1.1 1) (blkH blk6.1 0) (g2 b7F0.1 0) (g2 b7F0.1 1) (g2 b7F1.1 0) (g2 b7F1.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hv

end Q44

theorem bound_q44 {a x : ℕ} (ha : a < 44) (hc : a.Coprime 44) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 44 a x - (x : ℝ) / ((44 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q44.bound_q44 ha hc hx10 hx11

end
end A27AMod44

namespace A27AMod04Lin
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale20Edges A27AModCommon A27AHist20

noncomputable section

abbrev Lq2 : ℕ := 4723510535733597934549

abbrev L_linL : ℕ := 512
abbrev L_nLin : ℕ := 2414436
abbrev L_nBlks : ℕ := 4716
abbrev L_chkBlkS (qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq 1
  let c1 := Nat.mul (420 * 8 * R0) fwq
  let c4c1p := Nat.mul (4 * c1) phi
  let c3 := Nat.mul (420 * 8 * phiWheel) cMulV
  let c420fp := Nat.mul (Nat.mul 420 fwq) phi
  let c420sfp := Nat.mul (Nat.mul (420 * 8) fwq) phi
  chkBlkG 8 1 1 8 1 Lq2 31 start1 L_linL L_nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b

def L_chkChunkS (d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ) : Bool :=
  chkChunkG 8 1 1 8 1 Lq2 31 start1 L_linL L_nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW

theorem L_chkChunkS_elim {d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ}
    (hcnt : cnt ≤ 2 ^ d) (h : L_chkChunkS d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW = true) :
    ∀ b, st ≤ b → b < st + cnt → L_chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true :=
  chkChunkG_elim hcnt h

def L_chkLastS (qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ) : Bool :=
  bindN (nodeX1 L_nLin) fun l =>
  bindN (nodeX1 (Nat.add L_nLin 1)) fun u =>
  let dL := Nat.div l B0
  let dU := Nat.div u B0
  if Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU then false else
  let w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  let v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  bindN (sqrtInit w) fun sq =>
  if !(Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1))) then false else
  let jL := Nat.add start1 L_nLin
  let jU := Nat.add jL 1
  let jS := Nat.mul 1 (Nat.div jL 8)
  let jUS := Nat.mul 1 (Nat.div jU 8)
  let rL := unpackRegFrom regW dL
  let rU := unpackRegFrom regW dU
  let cLo := Nat.add (Nat.mul l (Nat.mul (Nat.sub jS R0) rL.il)) rL.oHiNeg
  let cHi := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add jUS 1) R0) rU.iu)) rU.oLoNeg
  Nat.blt lastLoV A27ACompare.half && Nat.blt lastHiV A27ACompare.half &&
  okLoOne 8 1 qMulV cMulV E E0 phi v sq cLo rL.nz rL.sumLogNz jL lastLoV &&
  okHiOne 8 1 qMulV cMulV E E0 phi w sq cHi rU.nz rU.sumLogNz jU lastHiV

def loLineW_q4 : ℕ := Nat.add A27AModData.loLineW_q4P0 (Nat.shiftLeft A27AModData.loLineW_q4P1 377280)
def hiLineW_q4 : ℕ := Nat.add A27AModData.hiLineW_q4P0 (Nat.shiftLeft A27AModData.hiLineW_q4P1 377280)
def lastLoV_q4 : ℕ := 77371190553416761609037648
def lastHiV_q4 : ℕ := 77371190555436225216986893

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkLast_ok : L_chkLastS 1 1 22 5 2 regW39 lastLoV_q4 lastHiV_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_0 : L_chkChunkS 8 148 0 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_1 : L_chkChunkS 8 148 148 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_2 : L_chkChunkS 8 148 296 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_3 : L_chkChunkS 8 148 444 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_4 : L_chkChunkS 8 148 592 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_5 : L_chkChunkS 8 148 740 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_6 : L_chkChunkS 8 148 888 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_7 : L_chkChunkS 8 148 1036 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_8 : L_chkChunkS 8 148 1184 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_9 : L_chkChunkS 8 148 1332 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_10 : L_chkChunkS 8 148 1480 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_11 : L_chkChunkS 8 148 1628 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_12 : L_chkChunkS 8 148 1776 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_13 : L_chkChunkS 8 148 1924 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_14 : L_chkChunkS 8 148 2072 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_15 : L_chkChunkS 8 148 2220 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_16 : L_chkChunkS 8 148 2368 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_17 : L_chkChunkS 8 148 2516 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_18 : L_chkChunkS 8 148 2664 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_19 : L_chkChunkS 8 148 2812 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_20 : L_chkChunkS 8 148 2960 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_21 : L_chkChunkS 8 148 3108 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_22 : L_chkChunkS 8 148 3256 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_23 : L_chkChunkS 8 148 3404 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_24 : L_chkChunkS 8 148 3552 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_25 : L_chkChunkS 8 148 3700 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_26 : L_chkChunkS 8 148 3848 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_27 : L_chkChunkS 8 148 3996 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_28 : L_chkChunkS 8 148 4144 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_29 : L_chkChunkS 8 148 4292 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_30 : L_chkChunkS 8 148 4440 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
abbrev chkBlk_31 : L_chkChunkS 8 128 4588 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 = true := by decide +kernel

theorem chkBlk_all : ∀ b < L_nBlks, L_chkBlkS 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 b = true := by
  intro b hb; dsimp only [L_nBlks] at hb
  by_cases h0 : b < 148
  · exact L_chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 296
  · exact L_chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 444
  · exact L_chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  by_cases h3 : b < 592
  · exact L_chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)
  by_cases h4 : b < 740
  · exact L_chkChunkS_elim (by decide) chkBlk_4 b (by omega) (by omega)
  by_cases h5 : b < 888
  · exact L_chkChunkS_elim (by decide) chkBlk_5 b (by omega) (by omega)
  by_cases h6 : b < 1036
  · exact L_chkChunkS_elim (by decide) chkBlk_6 b (by omega) (by omega)
  by_cases h7 : b < 1184
  · exact L_chkChunkS_elim (by decide) chkBlk_7 b (by omega) (by omega)
  by_cases h8 : b < 1332
  · exact L_chkChunkS_elim (by decide) chkBlk_8 b (by omega) (by omega)
  by_cases h9 : b < 1480
  · exact L_chkChunkS_elim (by decide) chkBlk_9 b (by omega) (by omega)
  by_cases h10 : b < 1628
  · exact L_chkChunkS_elim (by decide) chkBlk_10 b (by omega) (by omega)
  by_cases h11 : b < 1776
  · exact L_chkChunkS_elim (by decide) chkBlk_11 b (by omega) (by omega)
  by_cases h12 : b < 1924
  · exact L_chkChunkS_elim (by decide) chkBlk_12 b (by omega) (by omega)
  by_cases h13 : b < 2072
  · exact L_chkChunkS_elim (by decide) chkBlk_13 b (by omega) (by omega)
  by_cases h14 : b < 2220
  · exact L_chkChunkS_elim (by decide) chkBlk_14 b (by omega) (by omega)
  by_cases h15 : b < 2368
  · exact L_chkChunkS_elim (by decide) chkBlk_15 b (by omega) (by omega)
  by_cases h16 : b < 2516
  · exact L_chkChunkS_elim (by decide) chkBlk_16 b (by omega) (by omega)
  by_cases h17 : b < 2664
  · exact L_chkChunkS_elim (by decide) chkBlk_17 b (by omega) (by omega)
  by_cases h18 : b < 2812
  · exact L_chkChunkS_elim (by decide) chkBlk_18 b (by omega) (by omega)
  by_cases h19 : b < 2960
  · exact L_chkChunkS_elim (by decide) chkBlk_19 b (by omega) (by omega)
  by_cases h20 : b < 3108
  · exact L_chkChunkS_elim (by decide) chkBlk_20 b (by omega) (by omega)
  by_cases h21 : b < 3256
  · exact L_chkChunkS_elim (by decide) chkBlk_21 b (by omega) (by omega)
  by_cases h22 : b < 3404
  · exact L_chkChunkS_elim (by decide) chkBlk_22 b (by omega) (by omega)
  by_cases h23 : b < 3552
  · exact L_chkChunkS_elim (by decide) chkBlk_23 b (by omega) (by omega)
  by_cases h24 : b < 3700
  · exact L_chkChunkS_elim (by decide) chkBlk_24 b (by omega) (by omega)
  by_cases h25 : b < 3848
  · exact L_chkChunkS_elim (by decide) chkBlk_25 b (by omega) (by omega)
  by_cases h26 : b < 3996
  · exact L_chkChunkS_elim (by decide) chkBlk_26 b (by omega) (by omega)
  by_cases h27 : b < 4144
  · exact L_chkChunkS_elim (by decide) chkBlk_27 b (by omega) (by omega)
  by_cases h28 : b < 4292
  · exact L_chkChunkS_elim (by decide) chkBlk_28 b (by omega) (by omega)
  by_cases h29 : b < 4440
  · exact L_chkChunkS_elim (by decide) chkBlk_29 b (by omega) (by omega)
  by_cases h30 : b < 4588
  · exact L_chkChunkS_elim (by decide) chkBlk_30 b (by omega) (by omega)
  exact L_chkChunkS_elim (by decide) chkBlk_31 b (by omega) (by omega)

end
end A27AMod04Lin
