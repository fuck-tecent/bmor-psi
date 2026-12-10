import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.BanksC
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod80
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D11

namespace A27AMod96
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale17Edges A27AModCommon A27AHist17

noncomputable section
deriving instance DecidableEq for LeafWin
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q96 : ℕ := A27AModData.loLineW_q96
private def hiLineW_q96 : ℕ := A27AModData.hiLineW_q96
private def lastLoV_q96 : ℕ := 77371244715733802585576828
private def lastHiV_q96 : ℕ := 77371244719492564173537456

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkLast_ok : chkLastS 1 1 48 7 32 regW39 lastLoV_q96 lastHiV_q96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 48 7 32 regW39 loLineW_q96 hiLineW_q96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 48 7 32 regW39 loLineW_q96 hiLineW_q96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 48 7 32 regW39 loLineW_q96 hiLineW_q96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 48 7 32 regW39 loLineW_q96 hiLineW_q96 = true := by decide +kernel

private theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 48 7 32 regW39 loLineW_q96 hiLineW_q96 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q96 : LinSpec 96 48 7 loLineW_q96 hiLineW_q96 lastLoV_q96 lastHiV_q96 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 96) (qMulV := 1) (cMulV := 1) (E := 48) (E0 := 7) (phi := 32)
    (regW := regW39) (loLineW := loLineW_q96) (hiLineW := hiLineW_q96) (lastLoV := lastLoV_q96) (lastHiV := lastHiV_q96)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

namespace Q96

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 96
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 5 77 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 7 55 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 17 17 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 11 35 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 13 37 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 19 91 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 96 23 71 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 96 57120 [5, 7, 17] 384 168384 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 96) (t : ℝ) :
    A27ADensity.points 96 (16 * A27ALogShort.wheel) a t = A27ADensity.points 96 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 16 ∣ 96)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 96 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (96 : ℕ).totient)) (48 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 96 96 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 96 480 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 77) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 96 3360 rank2Q :=
    A27AEndpointRank.extend (p := 7) (z := 55) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 96 57120 rank3Q :=
    A27AEndpointRank.extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have hb0 : A27ADensity.ErrorBound 96 57120 ((384 : ℝ) / 57120) ((168384 : ℝ) / 57120) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h3
      (fastScanW_sound (W := 32) (d := 14) (ps := [5, 7, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 57120)
    (by decide : (11 : ℕ).Coprime 96) (by decide +kernel : A27ADensity.Invertible 96 11) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 628320)
    (by decide : (13 : ℕ).Coprime 96) (by decide +kernel : A27ADensity.Invertible 96 13) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 8168160)
    (by decide : (19 : ℕ).Coprime 96) (by decide +kernel : A27ADensity.Invertible 96 19) hb2
  have hb4 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 155195040)
    (by decide : (23 : ℕ).Coprime 96) (by decide +kernel : A27ADensity.Invertible 96 23) hb3
  have hW : 155195040 * 23 = 16 * A27ALogShort.wheel := by decide
  rw [hW] at hb4
  have hphi : (96 : ℕ).totient = 32 := by decide
  have hrho : ((384 : ℝ) / 57120) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (96 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (2 * (((168384 : ℝ) / 57120))))) ≤ (48 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb4 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 96).all fun a => !decide (a.Coprime 96) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 32) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 7 * (A27ALogShort.wheel * 32))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 96 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (96 : ℕ).totient)) (7 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 96 96 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 96 480 rank1Q :=
    A27AEndpointRank.extend (p := 5) (z := 77) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 96 3360 rank2Q :=
    A27AEndpointRank.extend (p := 7) (z := 55) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 96 57120 rank3Q :=
    A27AEndpointRank.extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 96 628320 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 96 8168160 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 96 155195040 rank6Q :=
    A27AEndpointRank.extend (p := 19) (z := 91) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 96 3569485920 rank7Q :=
    A27AEndpointRank.extend (p := 23) (z := 71) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 3569485920 = 16 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 96 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 32)) (E0 := 7) (by decide) hrw ep_ok
  have hphi : (96 : ℕ).totient = 32 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 37, 25, 61, 49, 85, 73, 13, 31, 91, 7, 67, 79, 43, 55, 19, 65, 5, 89, 29, 17, 53, 41, 77, 95, 59, 71, 35, 47, 11, 23, 83]
private def dlList : List ℕ := [0, 0, 0, 0, 0, 17, 0, 10, 0, 0, 0, 29, 0, 7, 0, 0, 0, 20, 0, 15, 0, 0, 0, 30, 0, 2, 0, 0, 0, 19, 0, 8, 0, 0, 0, 27, 0, 1, 0, 0, 0, 22, 0, 13, 0, 0, 0, 28, 0, 4, 0, 0, 0, 21, 0, 14, 0, 0, 0, 25, 0, 3, 0, 0, 0, 16, 0, 11, 0, 0, 0, 26, 0, 6, 0, 0, 0, 23, 0, 12, 0, 0, 0, 31, 0, 5, 0, 0, 0, 18, 0, 9, 0, 0, 0, 24]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 8 + b % 8) % 8) + 8 * (((a / 8) % 2 + (b / 8) % 2) % 2) + 16 * ((a / 16 + b / 16) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 8 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T8 (S)))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage8 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
private def sgn (a0 a1 a2 c : ℕ) : ℤ := e8 a0 (c % 8) * e2 a1 ((c / 8) % 2) * e2 a2 (c / 16)
private theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 8) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 32) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e8 a0 (c % 8)| ≤ 1 := e8_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 8) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 16)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e8 a0 (c % 8)| * |e2 a1 ((c / 8) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e8 a0 (c % 8))]
  nlinarith [abs_nonneg (e2 a2 (c / 16)), mul_nonneg (abs_nonneg (e8 a0 (c % 8))) (abs_nonneg (e2 a1 ((c / 8) % 2)))]
private def slotIdx : List ℕ := [64, 76, 72, 84, 80, 92, 88, 68, 74, 94, 66, 86, 90, 78, 82, 70, 85, 65, 93, 73, 69, 81, 77, 89, 95, 83, 87, 75, 79, 67, 71, 91]
private abbrev E_96 (u : ℕ) := { x : ℕ // x = expRowC u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er0 : E_96 64 := by refine ⟨?v, haveI _x : ?v = expRowC (64) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er1 : E_96 76 := by refine ⟨?v, haveI _x : ?v = expRowC (76) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er2 : E_96 72 := by refine ⟨?v, haveI _x : ?v = expRowC (72) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er3 : E_96 84 := by refine ⟨?v, haveI _x : ?v = expRowC (84) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er4 : E_96 80 := by refine ⟨?v, haveI _x : ?v = expRowC (80) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er5 : E_96 92 := by refine ⟨?v, haveI _x : ?v = expRowC (92) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er6 : E_96 88 := by refine ⟨?v, haveI _x : ?v = expRowC (88) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er7 : E_96 68 := by refine ⟨?v, haveI _x : ?v = expRowC (68) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er8 : E_96 74 := by refine ⟨?v, haveI _x : ?v = expRowC (74) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er9 : E_96 94 := by refine ⟨?v, haveI _x : ?v = expRowC (94) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er10 : E_96 66 := by refine ⟨?v, haveI _x : ?v = expRowC (66) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er11 : E_96 86 := by refine ⟨?v, haveI _x : ?v = expRowC (86) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er12 : E_96 90 := by refine ⟨?v, haveI _x : ?v = expRowC (90) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er13 : E_96 78 := by refine ⟨?v, haveI _x : ?v = expRowC (78) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er14 : E_96 82 := by refine ⟨?v, haveI _x : ?v = expRowC (82) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er15 : E_96 70 := by refine ⟨?v, haveI _x : ?v = expRowC (70) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er16 : E_96 85 := by refine ⟨?v, haveI _x : ?v = expRowC (85) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er17 : E_96 65 := by refine ⟨?v, haveI _x : ?v = expRowC (65) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er18 : E_96 93 := by refine ⟨?v, haveI _x : ?v = expRowC (93) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er19 : E_96 73 := by refine ⟨?v, haveI _x : ?v = expRowC (73) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er20 : E_96 69 := by refine ⟨?v, haveI _x : ?v = expRowC (69) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er21 : E_96 81 := by refine ⟨?v, haveI _x : ?v = expRowC (81) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er22 : E_96 77 := by refine ⟨?v, haveI _x : ?v = expRowC (77) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er23 : E_96 89 := by refine ⟨?v, haveI _x : ?v = expRowC (89) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er24 : E_96 95 := by refine ⟨?v, haveI _x : ?v = expRowC (95) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er25 : E_96 83 := by refine ⟨?v, haveI _x : ?v = expRowC (83) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er26 : E_96 87 := by refine ⟨?v, haveI _x : ?v = expRowC (87) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er27 : E_96 75 := by refine ⟨?v, haveI _x : ?v = expRowC (75) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er28 : E_96 79 := by refine ⟨?v, haveI _x : ?v = expRowC (79) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er29 : E_96 67 := by refine ⟨?v, haveI _x : ?v = expRowC (67) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er30 : E_96 71 := by refine ⟨?v, haveI _x : ?v = expRowC (71) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er31 : E_96 91 := by refine ⟨?v, haveI _x : ?v = expRowC (91) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 32 → rowExp c = expRowC (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | _ + 32, h => absurd h (by omega)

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

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), (((x.f1 : ℕ) : ZMod M96), (⟨((x.f2 : ℕ) : ZMod M96), ((x.f3 : ℕ) : ZMod M96)⟩, ⟨((x.f4 : ℕ) : ZMod M96), ((x.f6 : ℕ) : ZMod M96), ((x.f5 : ℕ) : ZMod M96), ((x.f7 : ℕ) : ZMod M96)⟩))), (((x.f8 : ℕ) : ZMod M96), (((x.f9 : ℕ) : ZMod M96), (⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩, ⟨((x.f12 : ℕ) : ZMod M96), ((x.f14 : ℕ) : ZMod M96), ((x.f13 : ℕ) : ZMod M96), ((x.f15 : ℕ) : ZMod M96)⟩)))), ((((x.f16 : ℕ) : ZMod M96), (((x.f17 : ℕ) : ZMod M96), (⟨((x.f18 : ℕ) : ZMod M96), ((x.f19 : ℕ) : ZMod M96)⟩, ⟨((x.f20 : ℕ) : ZMod M96), ((x.f22 : ℕ) : ZMod M96), ((x.f21 : ℕ) : ZMod M96), ((x.f23 : ℕ) : ZMod M96)⟩))), (((x.f24 : ℕ) : ZMod M96), (((x.f25 : ℕ) : ZMod M96), (⟨((x.f26 : ℕ) : ZMod M96), ((x.f27 : ℕ) : ZMod M96)⟩, ⟨((x.f28 : ℕ) : ZMod M96), ((x.f30 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96), ((x.f31 : ℕ) : ZMod M96)⟩)))))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 y3 y4 y5 y6 y7 j : ℕ) : ℕ :=
  let r4 := j % 4; bindZ (if r4 = 0 then Nat.add (Nat.add (y0) (y1)) (Nat.mul 2 (y2)) else if r4 = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y3)) else if r4 = 2 then sb (96 * nodes) (Nat.add (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y3))) fun t4 => bindZ (if r4 = 0 then y4 else if r4 = 1 then y5 else if r4 = 2 then y6 else y7) fun a4 => if j < 4 then Nat.add (t4) (Nat.mul 4 (a4)) else sb (96 * nodes) (t4) (Nat.mul 4 (a4))

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 8; let j1 := c / 8 % 2; let j2 := c / 16
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f16) (E2_invOut j2 x.f8 x.f24))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f17) (E2_invOut j2 x.f9 x.f25))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f18) (E2_invOut j2 x.f10 x.f26))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f19) (E2_invOut j2 x.f11 x.f27))) fun y3 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f4 x.f20) (E2_invOut j2 x.f12 x.f28))) fun y4 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f6 x.f22) (E2_invOut j2 x.f14 x.f30))) fun y5 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f5 x.f21) (E2_invOut j2 x.f13 x.f29))) fun y6 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f7 x.f23) (E2_invOut j2 x.f15 x.f31))) fun y7 =>
  invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 y5 y6 y7 j : ℕ) (hj : j < 8) :
    ((invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 j : ℕ) : ZMod M96) = (stage8 (ZMod M96)).inv ((y0 : ZMod M96), ((y1 : ZMod M96), (⟨(y2 : ZMod M96), (y3 : ZMod M96)⟩, ⟨(y4 : ZMod M96), (y5 : ZMod M96), (y6 : ZMod M96), (y7 : ZMod M96)⟩))) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage8
  simp only [bindZ_eq, hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 32) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 8 < 8 := Nat.mod_lt c (by decide)
  have hj1 : c / 8 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 16 < 2 := by omega
  have hdiv2 : c / 8 / 2 = c / 16 := Nat.div_div_eq_div_mul c 8 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage8 (ZMod M96)).n = 8 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ _ _ _ (c % 8) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 16) <;> interval_cases (c / 8 % 2) <;> (refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (Cyc8.ext ?_ ?_ ?_ ?_))) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
private def P1 : List ℕ := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30]
private def N1 : List ℕ := [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31]
private def P2 : List ℕ := [0,4,8,12,16,20,24,28]
private def N2 : List ℕ := [2,6,10,14,18,22,26,30]
private def P3 : List ℕ := [1,5,9,13,17,21,25,29]
private def N3 : List ℕ := [3,7,11,15,19,23,27,31]
private def P4 : List ℕ := [0,8,16,24]
private def N4 : List ℕ := [4,12,20,28]
private def P5 : List ℕ := [2,10,18,26]
private def N5 : List ℕ := [6,14,22,30]
private def P6 : List ℕ := [1,9,17,25]
private def N6 : List ℕ := [5,13,21,29]
private def P7 : List ℕ := [3,11,19,27]
private def N7 : List ℕ := [7,15,23,31]
private def P8 : List ℕ := [0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23]
private def N8 : List ℕ := [8,9,10,11,12,13,14,15,24,25,26,27,28,29,30,31]
private def P9 : List ℕ := [0,2,4,6,9,11,13,15,16,18,20,22,25,27,29,31]
private def N9 : List ℕ := [1,3,5,7,8,10,12,14,17,19,21,23,24,26,28,30]
private def P10 : List ℕ := [0,4,10,14,16,20,26,30]
private def N10 : List ℕ := [2,6,8,12,18,22,24,28]
private def P11 : List ℕ := [1,5,11,15,17,21,27,31]
private def N11 : List ℕ := [3,7,9,13,19,23,25,29]
private def P12 : List ℕ := [0,12,16,28]
private def N12 : List ℕ := [4,8,20,24]
private def P13 : List ℕ := [2,14,18,30]
private def N13 : List ℕ := [6,10,22,26]
private def P14 : List ℕ := [1,13,17,29]
private def N14 : List ℕ := [5,9,21,25]
private def P15 : List ℕ := [3,15,19,31]
private def N15 : List ℕ := [7,11,23,27]
private def P16 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def N16 : List ℕ := [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
private def P17 : List ℕ := [0,2,4,6,8,10,12,14,17,19,21,23,25,27,29,31]
private def N17 : List ℕ := [1,3,5,7,9,11,13,15,16,18,20,22,24,26,28,30]
private def P18 : List ℕ := [0,4,8,12,18,22,26,30]
private def N18 : List ℕ := [2,6,10,14,16,20,24,28]
private def P19 : List ℕ := [1,5,9,13,19,23,27,31]
private def N19 : List ℕ := [3,7,11,15,17,21,25,29]
private def P20 : List ℕ := [0,8,20,28]
private def N20 : List ℕ := [4,12,16,24]
private def P21 : List ℕ := [2,10,22,30]
private def N21 : List ℕ := [6,14,18,26]
private def P22 : List ℕ := [1,9,21,29]
private def N22 : List ℕ := [5,13,17,25]
private def P23 : List ℕ := [3,11,23,31]
private def N23 : List ℕ := [7,15,19,27]
private def P24 : List ℕ := [0,1,2,3,4,5,6,7,24,25,26,27,28,29,30,31]
private def N24 : List ℕ := [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
private def P25 : List ℕ := [0,2,4,6,9,11,13,15,17,19,21,23,24,26,28,30]
private def N25 : List ℕ := [1,3,5,7,8,10,12,14,16,18,20,22,25,27,29,31]
private def P26 : List ℕ := [0,4,10,14,18,22,24,28]
private def N26 : List ℕ := [2,6,8,12,16,20,26,30]
private def P27 : List ℕ := [1,5,11,15,19,23,25,29]
private def N27 : List ℕ := [3,7,9,13,17,21,27,31]
private def P28 : List ℕ := [0,12,20,24]
private def N28 : List ℕ := [4,8,16,28]
private def P29 : List ℕ := [2,14,22,26]
private def N29 : List ℕ := [6,10,18,30]
private def P30 : List ℕ := [1,13,21,25]
private def N30 : List ℕ := [5,9,17,29]
private def P31 : List ℕ := [3,15,23,27]
private def N31 : List ℕ := [7,11,19,31]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 32, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.2.1 = ∑ c ∈ range 32, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.2.2.1.re = ∑ c ∈ range 32, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.2.1.im = ∑ c ∈ range 32, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.2.2.c0 = ∑ c ∈ range 32, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.1.2.2.2.c2 = ∑ c ∈ range 32, (sgn 5 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.1.2.2.2.c1 = ∑ c ∈ range 32, (sgn 6 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.1.2.2.2.c3 = ∑ c ∈ range 32, (sgn 7 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 32, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.2.2.1 = ∑ c ∈ range 32, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).1.2.2.2.1.re = ∑ c ∈ range 32, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).1.2.2.2.1.im = ∑ c ∈ range 32, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).1.2.2.2.2.c0 = ∑ c ∈ range 32, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).1.2.2.2.2.c2 = ∑ c ∈ range 32, (sgn 5 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).1.2.2.2.2.c1 = ∑ c ∈ range 32, (sgn 6 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).1.2.2.2.2.c3 = ∑ c ∈ range 32, (sgn 7 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 32, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).2.1.2.1 = ∑ c ∈ range 32, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).2.1.2.2.1.re = ∑ c ∈ range 32, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).2.1.2.2.1.im = ∑ c ∈ range 32, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P19, N19, List.sum_cons]; ring
private theorem fl20 (u : ℕ → S) : (fw u).2.1.2.2.2.c0 = ∑ c ∈ range 32, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P20, N20, List.sum_cons]; ring
private theorem fl21 (u : ℕ → S) : (fw u).2.1.2.2.2.c2 = ∑ c ∈ range 32, (sgn 5 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 1) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P21, N21, List.sum_cons]; ring
private theorem fl22 (u : ℕ → S) : (fw u).2.1.2.2.2.c1 = ∑ c ∈ range 32, (sgn 6 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P22, N22, List.sum_cons]; ring
private theorem fl23 (u : ℕ → S) : (fw u).2.1.2.2.2.c3 = ∑ c ∈ range 32, (sgn 7 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P23, N23, List.sum_cons]; ring
private theorem fl24 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 32, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P24, N24, List.sum_cons]; ring
private theorem fl25 (u : ℕ → S) : (fw u).2.2.2.1 = ∑ c ∈ range 32, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P25, N25, List.sum_cons]; ring
private theorem fl26 (u : ℕ → S) : (fw u).2.2.2.2.1.re = ∑ c ∈ range 32, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P26, N26, List.sum_cons]; ring
private theorem fl27 (u : ℕ → S) : (fw u).2.2.2.2.1.im = ∑ c ∈ range 32, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P27, N27, List.sum_cons]; ring
private theorem fl28 (u : ℕ → S) : (fw u).2.2.2.2.2.c0 = ∑ c ∈ range 32, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P28, N28, List.sum_cons]; ring
private theorem fl29 (u : ℕ → S) : (fw u).2.2.2.2.2.c2 = ∑ c ∈ range 32, (sgn 5 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P29, N29, List.sum_cons]; ring
private theorem fl30 (u : ℕ → S) : (fw u).2.2.2.2.2.c1 = ∑ c ∈ range 32, (sgn 6 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P30, N30, List.sum_cons]; ring
private theorem fl31 (u : ℕ → S) : (fw u).2.2.2.2.2.c3 = ∑ c ∈ range 32, (sgn 7 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage8, P31, N31, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 32 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def get_Cyc8 (x : X4Q ℕ) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1 | 3 => x.2.2 | _ => 0

private def initB3Fn (r : ℕ → ℕ) : X4Q ℕ := ((sb (24 * len 2) (sumL r P4) (sumL r N4), sb (24 * len 2) (sumL r P5) (sumL r N5)), (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7)))
private noncomputable def initB3 : X4Q ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3LW : { r : List LeafWin // r = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB3 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3GetLW (i : ℕ) : LeafWin := b3LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F0 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F1 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : X4Q ℕ := ((sb (24 * len 2) (sumL r P12) (sumL r N12), sb (24 * len 2) (sumL r P13) (sumL r N13)), (sb (24 * len 2) (sumL r P14) (sumL r N14), sb (24 * len 2) (sumL r P15) (sumL r N15)))
private noncomputable def initB7 : X4Q ℕ := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7LW : { r : List LeafWin // r = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB7 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB7 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7GetLW (i : ℕ) : LeafWin := b7LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F0 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F1 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB8Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P16) (sumL r N16)
private noncomputable def initB8 : ℕ := initB8Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk8 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB8) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB9Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P17) (sumL r N17)
private noncomputable def initB9 : ℕ := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB10Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19))
private noncomputable def initB10 : (ℕ × ℕ) := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB11Fn (r : ℕ → ℕ) : X4Q ℕ := ((sb (24 * len 2) (sumL r P20) (sumL r N20), sb (24 * len 2) (sumL r P21) (sumL r N21)), (sb (24 * len 2) (sumL r P22) (sumL r N22), sb (24 * len 2) (sumL r P23) (sumL r N23)))
private noncomputable def initB11 : X4Q ℕ := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11LW : { r : List LeafWin // r = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB11 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB11 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b11GetLW (i : ℕ) : LeafWin := b11LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F0 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F1 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB12Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P24) (sumL r N24)
private noncomputable def initB12 : ℕ := initB12Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk12 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB13Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P25) (sumL r N25)
private noncomputable def initB13 : ℕ := initB13Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk13 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB14Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P26) (sumL r N26), sb (24 * len 2) (sumL r P27) (sumL r N27))
private noncomputable def initB14 : (ℕ × ℕ) := initB14Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk14 : { r : ℕ // r = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB15Fn (r : ℕ → ℕ) : X4Q ℕ := ((sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29)), (sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31)))
private noncomputable def initB15 : X4Q ℕ := initB15Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b15LW : { r : List LeafWin // r = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB15 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q8Ops (natOpsZ N)) 4 get_Cyc8 initB15 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b15GetLW (i : ℕ) : LeafWin := b15LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b15F0 : { r : List (ℕ × ℕ) // r = finChunk b15GetLW 0 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b15GetLW 0 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b15F1 : { r : List (ℕ × ℕ) // r = finChunk b15GetLW 2 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b15GetLW 2 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q96 lastLoV_q96) fun loTab =>
  bindZ (buildLinTabS hiLineW_q96 lastHiV_q96) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨A27AMod80.Q80.fullLo_0, A27AMod80.Q80.fullLo_4, A27AMod80.Q80.fullLo_8, A27AMod80.Q80.fullLo_9, (g1 b3F0.1 0), (g1 b3F0.1 1), (g1 b3F1.1 0), (g1 b3F1.1 1), A27AMod80.Q80.fullLo_16, A27AMod80.Q80.fullLo_20, A27AMod80.Q80.fullLo_24, A27AMod80.Q80.fullLo_25, (g1 b7F0.1 0), (g1 b7F0.1 1), (g1 b7F1.1 0), (g1 b7F1.1 1), (blkL blk8.1 0), (blkL blk9.1 0), (blkL blk10.1 0), (blkL blk10.1 1), (g1 b11F0.1 0), (g1 b11F0.1 1), (g1 b11F1.1 0), (g1 b11F1.1 1), (blkL blk12.1 0), (blkL blk13.1 0), (blkL blk14.1 0), (blkL blk14.1 1), (g1 b15F0.1 0), (g1 b15F0.1 1), (g1 b15F1.1 0), (g1 b15F1.1 1)⟩ ⟨A27AMod80.Q80.fullHi_0, A27AMod80.Q80.fullHi_4, A27AMod80.Q80.fullHi_8, A27AMod80.Q80.fullHi_9, (g2 b3F0.1 0), (g2 b3F0.1 1), (g2 b3F1.1 0), (g2 b3F1.1 1), A27AMod80.Q80.fullHi_16, A27AMod80.Q80.fullHi_20, A27AMod80.Q80.fullHi_24, A27AMod80.Q80.fullHi_25, (g2 b7F0.1 0), (g2 b7F0.1 1), (g2 b7F1.1 0), (g2 b7F1.1 1), (blkH blk8.1 0), (blkH blk9.1 0), (blkH blk10.1 0), (blkH blk10.1 1), (g2 b11F0.1 0), (g2 b11F0.1 1), (g2 b11F1.1 0), (g2 b11F1.1 1), (blkH blk12.1 0), (blkH blk13.1 0), (blkH blk14.1 0), (blkH blk14.1 1), (g2 b15F0.1 0), (g2 b15F0.1 1), (g2 b15F1.1 0), (g2 b15F1.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 96 :=
  mkGroupSpec 32 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 32, res c < 96 := G.res_lt
private theorem dl_spec_all : ∀ r < 96, r.Coprime 96 → dl r < 32 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 8 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 32) :
    rowExp c = packed 24 n1 (fun i => count 96 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 32 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsC.length ∧ unitSlotsC.getD (slotIdx.getD j 0) 0 = 144 + res j)) = true := by decide
  have hm := (allRange_eq 6 32 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowC_eq_packed (slotIdx.getD c 0) 96 144 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q96 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 32) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 96 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 32, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk



private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 0) A27AMod80.Q80.fullLo_0 A27AMod80.Q80.fullHi_0 := by
  have hp0 : tPair G M96 (sgn 0 0 0) A27AMod80.Q80.fullLo_0 A27AMod80.Q80.fullHi_0 := by
    have hs := A27AMod80.Q80.tpair_0 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 0 0) (sgn 0 0 0) (fun r => ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block1_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 0) A27AMod80.Q80.fullLo_4 A27AMod80.Q80.fullHi_4 := by
  have hp0 : tPair G M96 (sgn 1 0 0) A27AMod80.Q80.fullLo_4 A27AMod80.Q80.fullHi_4 := by
    have hs := A27AMod80.Q80.tpair_4 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 1 0) (sgn 1 0 0) (fun r => ([0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 0 0) A27AMod80.Q80.fullLo_8 A27AMod80.Q80.fullHi_8 ∧ tPair G M96 (sgn 3 0 0) A27AMod80.Q80.fullLo_9 A27AMod80.Q80.fullHi_9 := by
  have hp0 : tPair G M96 (sgn 2 0 0) A27AMod80.Q80.fullLo_8 A27AMod80.Q80.fullHi_8 := by
    have hs := A27AMod80.Q80.tpair_8 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 2 0) (sgn 2 0 0) (fun r => ([0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 3 0 0) A27AMod80.Q80.fullLo_9 A27AMod80.Q80.fullHi_9 := by
    have hs := A27AMod80.Q80.tpair_9 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 3 0) (sgn 3 0 0) (fun r => ([0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 4 0 0) (g1 b3F0.1 0) (g2 b3F0.1 0) ∧ tPair G M96 (sgn 5 0 0) (g1 b3F0.1 1) (g2 b3F0.1 1) ∧ tPair G M96 (sgn 6 0 0) (g1 b3F1.1 0) (g2 b3F1.1 0) ∧ tPair G M96 (sgn 7 0 0) (g1 b3F1.1 1) (g2 b3F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast8 (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2.2.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 4 0 0) P4 N4 _ (fl4 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 5 0 0) P5 N5 _ (fl5 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 6 0 0) P6 N6 _ (fl6 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 7 0 0) P7 N7 _ (fl7 _)
    exact Cyc8.ext c0 c2 c1 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc8 (ZMod M)), z = cast8 (fun x : ℕ => (x : ZMod M)) initB3 ^ k → z.c0 = sumK G k M (sgn 4 0 0) ∧ z.c2 = sumK G k M (sgn 5 0 0) ∧ z.c1 = sumK G k M (sgn 6 0 0) ∧ z.c3 = sumK G k M (sgn 7 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl4 _, fl5 _, fl6 _, fl7 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc8 (ZMod M)) (fun N => q8Ops (natOpsZ N)) (fun M => cast8 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q8Good (natGoodZ hM)) 4 get_Cyc8 initB3 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b3GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc8 v1 i) (get_Cyc8 v2 i) (get_Cyc8 v3 i) (get_Cyc8 v4 i) (get_Cyc8 v5 i) (get_Cyc8 v6 i) (get_Cyc8 v7 i) := fun i hi => by dsimp only [b3GetLW]; rw [b3LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 4 0 0) (SA 4 0 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b3F0.2) (fHi 0 b3F0.2),
    mk (sgn 5 0 0) (SA 5 0 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b3F0.2) (fHi 1 b3F0.2),
    mk (sgn 6 0 0) (SA 6 0 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b3F1.2) (fHi 0 b3F1.2),
    mk (sgn 7 0 0) (SA 7 0 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b3F1.2) (fHi 1 b3F1.2)⟩
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) A27AMod80.Q80.fullLo_16 A27AMod80.Q80.fullHi_16 := by
  have hp0 : tPair G M96 (sgn 0 1 0) A27AMod80.Q80.fullLo_16 A27AMod80.Q80.fullHi_16 := by
    have hs := A27AMod80.Q80.tpair_16 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 0 1) (sgn 0 1 0) (fun r => ([0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) A27AMod80.Q80.fullLo_20 A27AMod80.Q80.fullHi_20 := by
  have hp0 : tPair G M96 (sgn 1 1 0) A27AMod80.Q80.fullLo_20 A27AMod80.Q80.fullHi_20 := by
    have hs := A27AMod80.Q80.tpair_20 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 1 1) (sgn 1 1 0) (fun r => ([0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact hp0
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 1 0) A27AMod80.Q80.fullLo_24 A27AMod80.Q80.fullHi_24 ∧ tPair G M96 (sgn 3 1 0) A27AMod80.Q80.fullLo_25 A27AMod80.Q80.fullHi_25 := by
  have hp0 : tPair G M96 (sgn 2 1 0) A27AMod80.Q80.fullLo_24 A27AMod80.Q80.fullHi_24 := by
    have hs := A27AMod80.Q80.tpair_24 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 2 1) (sgn 2 1 0) (fun r => ([0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  have hp1 : tPair G M96 (sgn 3 1 0) A27AMod80.Q80.fullLo_25 A27AMod80.Q80.fullHi_25 := by
    have hs := A27AMod80.Q80.tpair_25 hM96
    have heq := sum_short_zmod_eq_of_dvd (B := B0) (M96 := M96) (nodes := nodes) (bin := logBin) (idxF := fun i => 4 * (start + i)) A27AMod80.Q80.G G (by decide) (by decide) (by decide : 16 ∣ 80) (by decide : 16 ∣ 96) (A27AMod80.Q80.sgn 0 3 1) (sgn 3 1 0) (fun r => ([0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0] : List ℤ).getD r 0) (by decide) (by decide)
    exact ⟨hs.1.trans heq.1, hs.2.trans heq.2⟩
  exact ⟨hp0, hp1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 4 1 0) (g1 b7F0.1 0) (g2 b7F0.1 0) ∧ tPair G M96 (sgn 5 1 0) (g1 b7F0.1 1) (g2 b7F0.1 1) ∧ tPair G M96 (sgn 6 1 0) (g1 b7F1.1 0) (g2 b7F1.1 0) ∧ tPair G M96 (sgn 7 1 0) (g1 b7F1.1 1) (g2 b7F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast8 (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 4 1 0) P12 N12 _ (fl12 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 5 1 0) P13 N13 _ (fl13 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 6 1 0) P14 N14 _ (fl14 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 7 1 0) P15 N15 _ (fl15 _)
    exact Cyc8.ext c0 c2 c1 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc8 (ZMod M)), z = cast8 (fun x : ℕ => (x : ZMod M)) initB7 ^ k → z.c0 = sumK G k M (sgn 4 1 0) ∧ z.c2 = sumK G k M (sgn 5 1 0) ∧ z.c1 = sumK G k M (sgn 6 1 0) ∧ z.c3 = sumK G k M (sgn 7 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl12 _, fl13 _, fl14 _, fl15 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc8 (ZMod M)) (fun N => q8Ops (natOpsZ N)) (fun M => cast8 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q8Good (natGoodZ hM)) 4 get_Cyc8 initB7 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b7GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc8 v1 i) (get_Cyc8 v2 i) (get_Cyc8 v3 i) (get_Cyc8 v4 i) (get_Cyc8 v5 i) (get_Cyc8 v6 i) (get_Cyc8 v7 i) := fun i hi => by dsimp only [b7GetLW]; rw [b7LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 4 1 0) (SA 4 1 0) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b7F0.2) (fHi 0 b7F0.2),
    mk (sgn 5 1 0) (SA 5 1 0) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b7F0.2) (fHi 1 b7F0.2),
    mk (sgn 6 1 0) (SA 6 1 0) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b7F1.2) (fHi 0 b7F1.2),
    mk (sgn 7 1 0) (SA 7 1 0) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b7F1.2) (fHi 1 b7F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block8_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) (blkL blk8.1 0) (blkH blk8.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB8 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB8, initB8Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P16 N16 _ (fl16 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB8 blk8.1 blk8.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl16 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block9_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (blkL blk9.1 0) (blkH blk9.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB9 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.1 := by
    intro M hM
    dsimp only [initB9, initB9Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P17 N17 _ (fl17 _)
    exact c0
  exact sound_S G hM96 (sgn 1 0 1) (SA 1 0 1) initB9 blk9.1 blk9.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl17 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block10_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 0 1) (blkL blk10.1 0) (blkH blk10.1 0) ∧ tPair G M96 (sgn 3 0 1) (blkL blk10.1 1) (blkH blk10.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB10 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2.1 := by
    intro M hM
    dsimp only [initB10, initB10Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P18 N18 _ (fl18 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 3 0 1) P19 N19 _ (fl19 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 2 0 1) (sgn 3 0 1) (SA 2 0 1) (SA 3 0 1) initB10 blk10.1 blk10.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl18 _, fl19 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block11_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 4 0 1) (g1 b11F0.1 0) (g2 b11F0.1 0) ∧ tPair G M96 (sgn 5 0 1) (g1 b11F0.1 1) (g2 b11F0.1 1) ∧ tPair G M96 (sgn 6 0 1) (g1 b11F1.1 0) (g2 b11F1.1 0) ∧ tPair G M96 (sgn 7 0 1) (g1 b11F1.1 1) (g2 b11F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast8 (fun x : ℕ => (x : ZMod M)) initB11 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2.2.2 := by
    intro M hM
    dsimp only [initB11, initB11Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 4 0 1) P20 N20 _ (fl20 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 5 0 1) P21 N21 _ (fl21 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 6 0 1) P22 N22 _ (fl22 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 7 0 1) P23 N23 _ (fl23 _)
    exact Cyc8.ext c0 c2 c1 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc8 (ZMod M)), z = cast8 (fun x : ℕ => (x : ZMod M)) initB11 ^ k → z.c0 = sumK G k M (sgn 4 0 1) ∧ z.c2 = sumK G k M (sgn 5 0 1) ∧ z.c1 = sumK G k M (sgn 6 0 1) ∧ z.c3 = sumK G k M (sgn 7 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl20 _, fl21 _, fl22 _, fl23 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc8 (ZMod M)) (fun N => q8Ops (natOpsZ N)) (fun M => cast8 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q8Good (natGoodZ hM)) 4 get_Cyc8 initB11 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b11GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc8 v1 i) (get_Cyc8 v2 i) (get_Cyc8 v3 i) (get_Cyc8 v4 i) (get_Cyc8 v5 i) (get_Cyc8 v6 i) (get_Cyc8 v7 i) := fun i hi => by dsimp only [b11GetLW]; rw [b11LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 4 0 1) (SA 4 0 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b11F0.2) (fHi 0 b11F0.2),
    mk (sgn 5 0 1) (SA 5 0 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b11F0.2) (fHi 1 b11F0.2),
    mk (sgn 6 0 1) (SA 6 0 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b11F1.2) (fHi 0 b11F1.2),
    mk (sgn 7 0 1) (SA 7 0 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b11F1.2) (fHi 1 b11F1.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block12_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk12.1 0) (blkH blk12.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB12 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB12, initB12Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P24 N24 _ (fl24 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB12 blk12.1 blk12.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl24 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block13_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (blkL blk13.1 0) (blkH blk13.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB13 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.1 := by
    intro M hM
    dsimp only [initB13, initB13Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P25 N25 _ (fl25 _)
    exact c0
  exact sound_S G hM96 (sgn 1 1 1) (SA 1 1 1) initB13 blk13.1 blk13.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl25 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block14_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 2 1 1) (blkL blk14.1 0) (blkH blk14.1 0) ∧ tPair G M96 (sgn 3 1 1) (blkL blk14.1 1) (blkH blk14.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → castI (fun x : ℕ => (x : ZMod M)) initB14 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2.1 := by
    intro M hM
    dsimp only [initB14, initB14Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P26 N26 _ (fl26 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P27 N27 _ (fl27 _)
    exact QuadraticAlgebra.ext c0 c1
  exact sound_Qi G hM96 (sgn 2 1 1) (sgn 3 1 1) (SA 2 1 1) (SA 3 1 1) initB14 blk14.1 blk14.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl26 _, fl27 _⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block15_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 4 1 1) (g1 b15F0.1 0) (g2 b15F0.1 0) ∧ tPair G M96 (sgn 5 1 1) (g1 b15F0.1 1) (g2 b15F0.1 1) ∧ tPair G M96 (sgn 6 1 1) (g1 b15F1.1 0) (g2 b15F1.1 0) ∧ tPair G M96 (sgn 7 1 1) (g1 b15F1.1 1) (g2 b15F1.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast8 (fun x : ℕ => (x : ZMod M)) initB15 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2.2.2 := by
    intro M hM
    dsimp only [initB15, initB15Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 4 1 1) P28 N28 _ (fl28 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 5 1 1) P29 N29 _ (fl29 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 6 1 1) P30 N30 _ (fl30 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 7 1 1) P31 N31 _ (fl31 _)
    exact Cyc8.ext c0 c2 c1 c3
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc8 (ZMod M)), z = cast8 (fun x : ℕ => (x : ZMod M)) initB15 ^ k → z.c0 = sumK G k M (sgn 4 1 1) ∧ z.c2 = sumK G k M (sgn 5 1 1) ∧ z.c1 = sumK G k M (sgn 6 1 1) ∧ z.c3 = sumK G k M (sgn 7 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl28 _, fl29 _, fl30 _, fl31 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hlw0⟩ := runLW_ex (Y := fun M => Cyc8 (ZMod M)) (fun N => q8Ops (natOpsZ N)) (fun M => cast8 (fun z : ℕ => (z : ZMod M))) (fun N M hM => q8Good (natGoodZ hM)) 4 get_Cyc8 initB15 hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hlw : ∀ i < 4, b15GetLW i = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) (get_Cyc8 v1 i) (get_Cyc8 v2 i) (get_Cyc8 v3 i) (get_Cyc8 v4 i) (get_Cyc8 v5 i) (get_Cyc8 v6 i) (get_Cyc8 v7 i) := fun i hi => by dsimp only [b15GetLW]; rw [b15LW.2]; exact hlw0 i hi
  obtain ⟨k1_0, k1_1, k1_2, k1_3⟩ := hx 1 M1 (by decide) (by decide) hM1 _ hc1
  obtain ⟨k2_0, k2_1, k2_2, k2_3⟩ := hx 2 M2 (by decide) (by decide) hM2 _ hc2
  obtain ⟨k3_0, k3_1, k3_2, k3_3⟩ := hx 3 M3 (by decide) (by decide) hM3 _ hc3
  obtain ⟨k4_0, k4_1, k4_2, k4_3⟩ := hx 4 M4 (by decide) (by decide) hM4 _ hc4
  obtain ⟨k5_0, k5_1, k5_2, k5_3⟩ := hx 5 M5 (by decide) (by decide) hM5 _ hc5
  obtain ⟨k6_0, k6_1, k6_2, k6_3⟩ := hx 6 M6 (by decide) (by decide) hM6 _ hc6
  obtain ⟨k7_0, k7_1, k7_2, k7_3⟩ := hx 7 M7 (by decide) (by decide) hM7 _ hc7
  have mk := fun {lo hi} s hs lw {z1 z2 z3 z4 z5 z6 z7} => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs lw (z1 := z1) (z2 := z2) (z3 := z3) (z4 := z4) (z5 := z5) (z6 := z6) (z7 := z7) (lo := lo) (hi := hi)
  exact ⟨mk (sgn 4 1 1) (SA 4 1 1) _ k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (hlw 0 (by decide)) (fLo 0 b15F0.2) (fHi 0 b15F0.2),
    mk (sgn 5 1 1) (SA 5 1 1) _ k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (hlw 1 (by decide)) (fLo 1 b15F0.2) (fHi 1 b15F0.2),
    mk (sgn 6 1 1) (SA 6 1 1) _ k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (hlw 2 (by decide)) (fLo 0 b15F1.2) (fHi 0 b15F1.2),
    mk (sgn 7 1 1) (SA 7 1 1) _ k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (hlw 3 (by decide)) (fLo 1 b15F1.2) (fHi 1 b15F1.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 96) (hc : a.Coprime 96) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q96 lastLoV_q96))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q96 lastHiV_q96))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 96 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 96 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 96 a x - (x : ℝ) / ((96 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 32 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (96 : ℕ).totient = 32 := by decide
  have habs : ∀ k < nodes, |((96 : ℕ).totient : ℤ) * shortLoGen 96 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((96 : ℕ).totient : ℤ) * shortHiGen 96 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 96 32 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((96 : ℕ).totient : ℤ) * shortLoGen 96 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 32 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((96 : ℕ).totient : ℤ) * shortHiGen 96 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 32 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((96 : ℕ).totient : ℤ) * shortLoGen 96 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((96 : ℕ).totient : ℤ) * shortHiGen 96 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 1 96 48 7 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 96 B0 logBin a (4 * (start + k))) (shortHiGen 96 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 96 : ℝ) * A27AIntegerNode.psi 96 a (nodeX k)) := fun k hk => by
    have hs := sound17 (q := 96) (E := 48) (E0 := 7) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox17_eq 96 B0 a _).1, (shortBox17_eq 96 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q96
  exact interval_of_allLe_bound (s := 1) (shMul := 1) (q := 96) (E := 48) (E0 := 7) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q96 {a x : ℕ} (ha : a < 96) (hc : a.Coprime 96) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 96 a x - (x : ℝ) / ((96 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 96 a x - (x : ℝ) / ((96 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  have hb1 := block1_sound hM96
  obtain ⟨hb2, hb3⟩ := block2_sound hM96
  obtain ⟨hb4, hb5, hb6, hb7⟩ := block3_sound hM96
  have hb8 := block4_sound hM96
  have hb9 := block5_sound hM96
  obtain ⟨hb10, hb11⟩ := block6_sound hM96
  obtain ⟨hb12, hb13, hb14, hb15⟩ := block7_sound hM96
  have hb16 := block8_sound hM96
  have hb17 := block9_sound hM96
  obtain ⟨hb18, hb19⟩ := block10_sound hM96
  obtain ⟨hb20, hb21, hb22, hb23⟩ := block11_sound hM96
  have hb24 := block12_sound hM96
  have hb25 := block13_sound hM96
  obtain ⟨hb26, hb27⟩ := block14_sound hM96
  obtain ⟨hb28, hb29, hb30, hb31⟩ := block15_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 4 0 0) l4 h4 → tPair G M96 (sgn 5 0 0) l5 h5 → tPair G M96 (sgn 6 0 0) l6 h6 → tPair G M96 (sgn 7 0 0) l7 h7 → tPair G M96 (sgn 0 1 0) l8 h8 → tPair G M96 (sgn 1 1 0) l9 h9 → tPair G M96 (sgn 2 1 0) l10 h10 → tPair G M96 (sgn 3 1 0) l11 h11 → tPair G M96 (sgn 4 1 0) l12 h12 → tPair G M96 (sgn 5 1 0) l13 h13 → tPair G M96 (sgn 6 1 0) l14 h14 → tPair G M96 (sgn 7 1 0) l15 h15 → tPair G M96 (sgn 0 0 1) l16 h16 → tPair G M96 (sgn 1 0 1) l17 h17 → tPair G M96 (sgn 2 0 1) l18 h18 → tPair G M96 (sgn 3 0 1) l19 h19 → tPair G M96 (sgn 4 0 1) l20 h20 → tPair G M96 (sgn 5 0 1) l21 h21 → tPair G M96 (sgn 6 0 1) l22 h22 → tPair G M96 (sgn 7 0 1) l23 h23 → tPair G M96 (sgn 0 1 1) l24 h24 → tPair G M96 (sgn 1 1 1) l25 h25 → tPair G M96 (sgn 2 1 1) l26 h26 → tPair G M96 (sgn 3 1 1) l27 h27 → tPair G M96 (sgn 4 1 1) l28 h28 → tPair G M96 (sgn 5 1 1) l29 h29 → tPair G M96 (sgn 6 1 1) l30 h30 → tPair G M96 (sgn 7 1 1) l31 h31 →
      checkAll (buildLinTabS loLineW_q96 lastLoV_q96) (buildLinTabS hiLineW_q96 lastHiV_q96) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ = true →
      |A27AIntegerNode.psi 96 a x - (x : ℝ) / ((96 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 96 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 96 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ hM96 ha hc hx10 hx11 linSpec_q96.1 linSpec_q96.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (Prod.ext ((a1.1.trans (fl1 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a2.1.trans (fl2 uL).symm)) ((a3.1.trans (fl3 uL).symm))) (Cyc8.ext ((a4.1.trans (fl4 uL).symm)) ((a6.1.trans (fl6 uL).symm)) ((a5.1.trans (fl5 uL).symm)) ((a7.1.trans (fl7 uL).symm)))))) (Prod.ext ((a8.1.trans (fl8 uL).symm)) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))) (Cyc8.ext ((a12.1.trans (fl12 uL).symm)) ((a14.1.trans (fl14 uL).symm)) ((a13.1.trans (fl13 uL).symm)) ((a15.1.trans (fl15 uL).symm))))))) (Prod.ext (Prod.ext ((a16.1.trans (fl16 uL).symm)) (Prod.ext ((a17.1.trans (fl17 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a18.1.trans (fl18 uL).symm)) ((a19.1.trans (fl19 uL).symm))) (Cyc8.ext ((a20.1.trans (fl20 uL).symm)) ((a22.1.trans (fl22 uL).symm)) ((a21.1.trans (fl21 uL).symm)) ((a23.1.trans (fl23 uL).symm)))))) (Prod.ext ((a24.1.trans (fl24 uL).symm)) (Prod.ext ((a25.1.trans (fl25 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a26.1.trans (fl26 uL).symm)) ((a27.1.trans (fl27 uL).symm))) (Cyc8.ext ((a28.1.trans (fl28 uL).symm)) ((a30.1.trans (fl30 uL).symm)) ((a29.1.trans (fl29 uL).symm)) ((a31.1.trans (fl31 uL).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (Prod.ext ((a1.2.trans (fl1 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a2.2.trans (fl2 uH).symm)) ((a3.2.trans (fl3 uH).symm))) (Cyc8.ext ((a4.2.trans (fl4 uH).symm)) ((a6.2.trans (fl6 uH).symm)) ((a5.2.trans (fl5 uH).symm)) ((a7.2.trans (fl7 uH).symm)))))) (Prod.ext ((a8.2.trans (fl8 uH).symm)) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))) (Cyc8.ext ((a12.2.trans (fl12 uH).symm)) ((a14.2.trans (fl14 uH).symm)) ((a13.2.trans (fl13 uH).symm)) ((a15.2.trans (fl15 uH).symm))))))) (Prod.ext (Prod.ext ((a16.2.trans (fl16 uH).symm)) (Prod.ext ((a17.2.trans (fl17 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a18.2.trans (fl18 uH).symm)) ((a19.2.trans (fl19 uH).symm))) (Cyc8.ext ((a20.2.trans (fl20 uH).symm)) ((a22.2.trans (fl22 uH).symm)) ((a21.2.trans (fl21 uH).symm)) ((a23.2.trans (fl23 uH).symm)))))) (Prod.ext ((a24.2.trans (fl24 uH).symm)) (Prod.ext ((a25.2.trans (fl25 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a26.2.trans (fl26 uH).symm)) ((a27.2.trans (fl27 uH).symm))) (Cyc8.ext ((a28.2.trans (fl28 uH).symm)) ((a30.2.trans (fl30 uH).symm)) ((a29.2.trans (fl29 uH).symm)) ((a31.2.trans (fl31 uH).symm)))))))) hchk
  exact hwrap A27AMod80.Q80.fullLo_0 A27AMod80.Q80.fullLo_4 A27AMod80.Q80.fullLo_8 A27AMod80.Q80.fullLo_9 (g1 b3F0.1 0) (g1 b3F0.1 1) (g1 b3F1.1 0) (g1 b3F1.1 1) A27AMod80.Q80.fullLo_16 A27AMod80.Q80.fullLo_20 A27AMod80.Q80.fullLo_24 A27AMod80.Q80.fullLo_25 (g1 b7F0.1 0) (g1 b7F0.1 1) (g1 b7F1.1 0) (g1 b7F1.1 1) (blkL blk8.1 0) (blkL blk9.1 0) (blkL blk10.1 0) (blkL blk10.1 1) (g1 b11F0.1 0) (g1 b11F0.1 1) (g1 b11F1.1 0) (g1 b11F1.1 1) (blkL blk12.1 0) (blkL blk13.1 0) (blkL blk14.1 0) (blkL blk14.1 1) (g1 b15F0.1 0) (g1 b15F0.1 1) (g1 b15F1.1 0) (g1 b15F1.1 1) A27AMod80.Q80.fullHi_0 A27AMod80.Q80.fullHi_4 A27AMod80.Q80.fullHi_8 A27AMod80.Q80.fullHi_9 (g2 b3F0.1 0) (g2 b3F0.1 1) (g2 b3F1.1 0) (g2 b3F1.1 1) A27AMod80.Q80.fullHi_16 A27AMod80.Q80.fullHi_20 A27AMod80.Q80.fullHi_24 A27AMod80.Q80.fullHi_25 (g2 b7F0.1 0) (g2 b7F0.1 1) (g2 b7F1.1 0) (g2 b7F1.1 1) (blkH blk8.1 0) (blkH blk9.1 0) (blkH blk10.1 0) (blkH blk10.1 1) (g2 b11F0.1 0) (g2 b11F0.1 1) (g2 b11F1.1 0) (g2 b11F1.1 1) (blkH blk12.1 0) (blkH blk13.1 0) (blkH blk14.1 0) (blkH blk14.1 1) (g2 b15F0.1 0) (g2 b15F0.1 1) (g2 b15F1.1 0) (g2 b15F1.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hv

end Q96

theorem bound_q96 {a x : ℕ} (ha : a < 96) (hc : a.Coprime 96) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 96 a x - (x : ℝ) / ((96 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q96.bound_q96 ha hc hx10 hx11

end
end A27AMod96
