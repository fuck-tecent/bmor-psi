import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D11

namespace A27AMod76
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale16Edges A27AModCommon A27AHist16

noncomputable section
deriving instance DecidableEq for LeafWin
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q76 : ℕ := A27AModData.loLineW_q76
private def hiLineW_q76 : ℕ := A27AModData.hiLineW_q76
private def lastLoV_q76 : ℕ := 77371248585381138743970006
private def lastHiV_q76 : ℕ := 77371248587415076439550944

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkLast_ok : chkLastS 1 1 33 8 36 regW39 lastLoV_q76 lastHiV_q76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 33 8 36 regW39 loLineW_q76 hiLineW_q76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 33 8 36 regW39 loLineW_q76 hiLineW_q76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 33 8 36 regW39 loLineW_q76 hiLineW_q76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 33 8 36 regW39 loLineW_q76 hiLineW_q76 = true := by decide +kernel

private theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 33 8 36 regW39 loLineW_q76 hiLineW_q76 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q76 : LinSpec 76 33 8 loLineW_q76 hiLineW_q76 lastLoV_q76 lastHiV_q76 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 76) (qMulV := 1) (cMulV := 1) (E := 33) (E0 := 8) (phi := 36)
    (regW := regW39) (loLineW := loLineW_q76) (hiLineW := hiLineW_q76) (lastLoV := lastLoV_q76) (lastHiV := lastHiV_q76)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

namespace Q76

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 76
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 3 51 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 5 61 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 7 11 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 11 7 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 13 41 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 17 9 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 76 23 43 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 76 87780 [3, 5, 7, 11] 480 355140 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 76) (t : ℝ) :
    A27ADensity.points 76 (2 * A27ALogShort.wheel) a t = A27ADensity.points 76 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 2 ∣ 76)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 76 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (76 : ℕ).totient)) (33 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 76 76 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 76 228 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 76 1140 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 76 7980 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 76 87780 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : A27ADensity.ErrorBound 76 87780 ((480 : ℝ) / 87780) ((355140 : ℝ) / 87780) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [3, 5, 7, 11]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 13) (by decide : (13 : ℕ).Coprime 87780)
    (by decide : (13 : ℕ).Coprime 76) (by decide +kernel : A27ADensity.Invertible 76 13) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 1141140)
    (by decide : (17 : ℕ).Coprime 76) (by decide +kernel : A27ADensity.Invertible 76 17) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 19399380)
    (by decide : (23 : ℕ).Coprime 76) (by decide +kernel : A27ADensity.Invertible 76 23) hb2
  have hW : 19399380 * 23 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (76 : ℕ).totient = 36 := by decide
  have hrho : ((480 : ℝ) / 87780) * (1 - 1 / (13 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (76 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((355140 : ℝ) / 87780)))) ≤ (33 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 76).all fun a => !decide (a.Coprime 76) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 36) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 8 * (A27ALogShort.wheel * 36))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 76 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (76 : ℕ).totient)) (8 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 76 76 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 76 228 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 76 1140 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 76 7980 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 76 87780 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 76 1141140 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 76 19399380 rank6Q :=
    A27AEndpointRank.extend (p := 17) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 76 446185740 rank7Q :=
    A27AEndpointRank.extend (p := 23) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 446185740 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 76 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 36)) (E0 := 8) (by decide) hrw ep_ok
  have hphi : (76 : ℕ).totient = 36 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

def resList : List ℕ := [1, 61, 73, 45, 9, 17, 49, 25, 5, 37, 53, 41, 69, 29, 21, 65, 13, 33, 39, 23, 35, 7, 47, 55, 11, 63, 43, 75, 15, 3, 31, 67, 59, 27, 51, 71]
def dlList : List ℕ := [0, 0, 0, 29, 0, 8, 0, 21, 0, 4, 0, 24, 0, 16, 0, 28, 0, 5, 0, 0, 0, 14, 0, 19, 0, 7, 0, 33, 0, 13, 0, 30, 0, 17, 0, 20, 0, 9, 0, 18, 0, 11, 0, 26, 0, 3, 0, 22, 0, 6, 0, 34, 0, 10, 0, 23, 0, 0, 0, 32, 0, 1, 0, 25, 0, 15, 0, 31, 0, 12, 0, 35, 0, 2, 0, 27]
def res (c : ℕ) : ℕ := resList.getD c 0
def dl (r : ℕ) : ℕ := dlList.getD r 0
def gop (a b : ℕ) : ℕ := ((a % 9 + b % 9) % 9) + 9 * (((a / 9) % 2 + (b / 9) % 2) % 2) + 18 * ((a / 18 + b / 18) % 2)
def cdivQ : ℕ → ℕ → ℕ := cdivP 9 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T9 (S)))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage9 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
def sgn (a0 a1 a2 c : ℕ) : ℤ := e9 a0 (c % 9) * e2 a1 ((c / 9) % 2) * e2 a2 (c / 18)
private theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 9) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 36) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e9 a0 (c % 9)| ≤ 1 := e9_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 9) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 18)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e9 a0 (c % 9)| * |e2 a1 ((c / 9) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e9 a0 (c % 9))]
  nlinarith [abs_nonneg (e2 a2 (c / 18)), mul_nonneg (abs_nonneg (e9 a0 (c % 9))) (abs_nonneg (e2 a1 ((c / 9) % 2)))]
private def slotIdx : List ℕ := [0, 28, 34, 21, 4, 8, 23, 11, 2, 17, 25, 19, 32, 13, 9, 30, 6, 15, 18, 10, 16, 3, 22, 26, 5, 29, 20, 35, 7, 1, 14, 31, 27, 12, 24, 33]
private abbrev E_76 (u : ℕ) := { x : ℕ // x = expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er0 : E_76 0 := by refine ⟨?v, haveI _x : ?v = expRowA (0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er1 : E_76 28 := by refine ⟨?v, haveI _x : ?v = expRowA (28) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er2 : E_76 34 := by refine ⟨?v, haveI _x : ?v = expRowA (34) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er3 : E_76 21 := by refine ⟨?v, haveI _x : ?v = expRowA (21) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er4 : E_76 4 := by refine ⟨?v, haveI _x : ?v = expRowA (4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er5 : E_76 8 := by refine ⟨?v, haveI _x : ?v = expRowA (8) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er6 : E_76 23 := by refine ⟨?v, haveI _x : ?v = expRowA (23) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er7 : E_76 11 := by refine ⟨?v, haveI _x : ?v = expRowA (11) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er8 : E_76 2 := by refine ⟨?v, haveI _x : ?v = expRowA (2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er9 : E_76 17 := by refine ⟨?v, haveI _x : ?v = expRowA (17) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er10 : E_76 25 := by refine ⟨?v, haveI _x : ?v = expRowA (25) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er11 : E_76 19 := by refine ⟨?v, haveI _x : ?v = expRowA (19) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er12 : E_76 32 := by refine ⟨?v, haveI _x : ?v = expRowA (32) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er13 : E_76 13 := by refine ⟨?v, haveI _x : ?v = expRowA (13) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er14 : E_76 9 := by refine ⟨?v, haveI _x : ?v = expRowA (9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er15 : E_76 30 := by refine ⟨?v, haveI _x : ?v = expRowA (30) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er16 : E_76 6 := by refine ⟨?v, haveI _x : ?v = expRowA (6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er17 : E_76 15 := by refine ⟨?v, haveI _x : ?v = expRowA (15) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er18 : E_76 18 := by refine ⟨?v, haveI _x : ?v = expRowA (18) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er19 : E_76 10 := by refine ⟨?v, haveI _x : ?v = expRowA (10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er20 : E_76 16 := by refine ⟨?v, haveI _x : ?v = expRowA (16) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er21 : E_76 3 := by refine ⟨?v, haveI _x : ?v = expRowA (3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er22 : E_76 22 := by refine ⟨?v, haveI _x : ?v = expRowA (22) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er23 : E_76 26 := by refine ⟨?v, haveI _x : ?v = expRowA (26) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er24 : E_76 5 := by refine ⟨?v, haveI _x : ?v = expRowA (5) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er25 : E_76 29 := by refine ⟨?v, haveI _x : ?v = expRowA (29) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er26 : E_76 20 := by refine ⟨?v, haveI _x : ?v = expRowA (20) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er27 : E_76 35 := by refine ⟨?v, haveI _x : ?v = expRowA (35) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er28 : E_76 7 := by refine ⟨?v, haveI _x : ?v = expRowA (7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er29 : E_76 1 := by refine ⟨?v, haveI _x : ?v = expRowA (1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er30 : E_76 14 := by refine ⟨?v, haveI _x : ?v = expRowA (14) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er31 : E_76 31 := by refine ⟨?v, haveI _x : ?v = expRowA (31) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er32 : E_76 27 := by refine ⟨?v, haveI _x : ?v = expRowA (27) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er33 : E_76 12 := by refine ⟨?v, haveI _x : ?v = expRowA (12) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er34 : E_76 24 := by refine ⟨?v, haveI _x : ?v = expRowA (24) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def er35 : E_76 33 := by refine ⟨?v, haveI _x : ?v = expRowA (33) := (by conv => rhs; whnf); ?_⟩; decide +kernel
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
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 36 → rowExp c = expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | _ + 36, h => absurd h (by omega)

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

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), (⟨((x.f1 : ℕ) : ZMod M96), ((x.f2 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f3 : ℕ) : ZMod M96), ((x.f4 : ℕ) : ZMod M96)⟩, ⟨((x.f5 : ℕ) : ZMod M96), ((x.f6 : ℕ) : ZMod M96)⟩, ⟨((x.f7 : ℕ) : ZMod M96), ((x.f8 : ℕ) : ZMod M96)⟩⟩)), (((x.f9 : ℕ) : ZMod M96), (⟨((x.f10 : ℕ) : ZMod M96), ((x.f11 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f12 : ℕ) : ZMod M96), ((x.f13 : ℕ) : ZMod M96)⟩, ⟨((x.f14 : ℕ) : ZMod M96), ((x.f15 : ℕ) : ZMod M96)⟩, ⟨((x.f16 : ℕ) : ZMod M96), ((x.f17 : ℕ) : ZMod M96)⟩⟩))), ((((x.f18 : ℕ) : ZMod M96), (⟨((x.f19 : ℕ) : ZMod M96), ((x.f20 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f21 : ℕ) : ZMod M96), ((x.f22 : ℕ) : ZMod M96)⟩, ⟨((x.f23 : ℕ) : ZMod M96), ((x.f24 : ℕ) : ZMod M96)⟩, ⟨((x.f25 : ℕ) : ZMod M96), ((x.f26 : ℕ) : ZMod M96)⟩⟩)), (((x.f27 : ℕ) : ZMod M96), (⟨((x.f28 : ℕ) : ZMod M96), ((x.f29 : ℕ) : ZMod M96)⟩, ⟨⟨((x.f30 : ℕ) : ZMod M96), ((x.f31 : ℕ) : ZMod M96)⟩, ⟨((x.f32 : ℕ) : ZMod M96), ((x.f33 : ℕ) : ZMod M96)⟩, ⟨((x.f34 : ℕ) : ZMod M96), ((x.f35 : ℕ) : ZMod M96)⟩⟩))))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) : ℕ :=
  let r := j % 3; bindZ (if r = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 2 (y1))) (y2) else if r = 1 then Nat.add (sb (96 * nodes) (y0) (y1)) (Nat.mul 2 (y2)) else sb (96 * nodes) (sb (96 * nodes) (y0) (y1)) (y2)) fun v3 => bindZ (if r = 0 then y3 else if r = 1 then y5 else y7) fun ar => bindZ (if r = 0 then y4 else if r = 1 then y6 else y8) fun br => if j < 3 then sb (96 * nodes) (Nat.add (v3) (Nat.mul 6 (ar))) (Nat.mul 3 (br)) else if j < 6 then Nat.add (sb (96 * nodes) (v3) (Nat.mul 3 (ar))) (Nat.mul 6 (br)) else sb (96 * nodes) (sb (96 * nodes) (v3) (Nat.mul 3 (ar))) (Nat.mul 3 (br))

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 9; let j1 := c / 9 % 2; let j2 := c / 18
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f18) (E2_invOut j2 x.f9 x.f27))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f19) (E2_invOut j2 x.f10 x.f28))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f20) (E2_invOut j2 x.f11 x.f29))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f21) (E2_invOut j2 x.f12 x.f30))) fun y3 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f4 x.f22) (E2_invOut j2 x.f13 x.f31))) fun y4 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f5 x.f23) (E2_invOut j2 x.f14 x.f32))) fun y5 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f6 x.f24) (E2_invOut j2 x.f15 x.f33))) fun y6 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f7 x.f25) (E2_invOut j2 x.f16 x.f34))) fun y7 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f8 x.f26) (E2_invOut j2 x.f17 x.f35))) fun y8 =>
  invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) (hj : j < 9) :
    ((invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 j : ℕ) : ZMod M96) = (stage9 (ZMod M96)).inv ((y0 : ZMod M96), (⟨(y1 : ZMod M96), (y2 : ZMod M96)⟩, ⟨⟨(y3 : ZMod M96), (y4 : ZMod M96)⟩, ⟨(y5 : ZMod M96), (y6 : ZMod M96)⟩, ⟨(y7 : ZMod M96), (y8 : ZMod M96)⟩⟩)) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage9
  simp only [bindZ_eq, hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96]

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 36) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 9 < 9 := Nat.mod_lt c (by decide)
  have hj1 : c / 9 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 18 < 2 := by omega
  have hdiv2 : c / 9 / 2 = c / 18 := Nat.div_div_eq_div_mul c 9 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage9 (ZMod M96)).n = 9 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ _ _ _ _ (c % 9) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 18) <;> interval_cases (c / 9 % 2) <;> (refine Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (CubicAlgebra.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_))) <;> simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
private def P1 : List ℕ := [0,3,6,9,12,15,18,21,24,27,30,33]
private def N1 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35]
private def P2 : List ℕ := [1,4,7,10,13,16,19,22,25,28,31,34]
private def N2 : List ℕ := [2,5,8,11,14,17,20,23,26,29,32,35]
private def P3 : List ℕ := [0,9,18,27]
private def N3 : List ℕ := [6,15,24,33]
private def P4 : List ℕ := [3,12,21,30]
private def N4 : List ℕ := [6,15,24,33]
private def P5 : List ℕ := [1,10,19,28]
private def N5 : List ℕ := [7,16,25,34]
private def P6 : List ℕ := [4,13,22,31]
private def N6 : List ℕ := [7,16,25,34]
private def P7 : List ℕ := [2,11,20,29]
private def N7 : List ℕ := [8,17,26,35]
private def P8 : List ℕ := [5,14,23,32]
private def N8 : List ℕ := [8,17,26,35]
private def P9 : List ℕ := [0,1,2,3,4,5,6,7,8,18,19,20,21,22,23,24,25,26]
private def N9 : List ℕ := [9,10,11,12,13,14,15,16,17,27,28,29,30,31,32,33,34,35]
private def P10 : List ℕ := [0,3,6,11,14,17,18,21,24,29,32,35]
private def N10 : List ℕ := [2,5,8,9,12,15,20,23,26,27,30,33]
private def P11 : List ℕ := [1,4,7,11,14,17,19,22,25,29,32,35]
private def N11 : List ℕ := [2,5,8,10,13,16,20,23,26,28,31,34]
private def P12 : List ℕ := [0,15,18,33]
private def N12 : List ℕ := [6,9,24,27]
private def P13 : List ℕ := [3,15,21,33]
private def N13 : List ℕ := [6,12,24,30]
private def P14 : List ℕ := [1,16,19,34]
private def N14 : List ℕ := [7,10,25,28]
private def P15 : List ℕ := [4,16,22,34]
private def N15 : List ℕ := [7,13,25,31]
private def P16 : List ℕ := [2,17,20,35]
private def N16 : List ℕ := [8,11,26,29]
private def P17 : List ℕ := [5,17,23,35]
private def N17 : List ℕ := [8,14,26,32]
private def P18 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
private def N18 : List ℕ := [18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35]
private def P19 : List ℕ := [0,3,6,9,12,15,20,23,26,29,32,35]
private def N19 : List ℕ := [2,5,8,11,14,17,18,21,24,27,30,33]
private def P20 : List ℕ := [1,4,7,10,13,16,20,23,26,29,32,35]
private def N20 : List ℕ := [2,5,8,11,14,17,19,22,25,28,31,34]
private def P21 : List ℕ := [0,9,24,33]
private def N21 : List ℕ := [6,15,18,27]
private def P22 : List ℕ := [3,12,24,33]
private def N22 : List ℕ := [6,15,21,30]
private def P23 : List ℕ := [1,10,25,34]
private def N23 : List ℕ := [7,16,19,28]
private def P24 : List ℕ := [4,13,25,34]
private def N24 : List ℕ := [7,16,22,31]
private def P25 : List ℕ := [2,11,26,35]
private def N25 : List ℕ := [8,17,20,29]
private def P26 : List ℕ := [5,14,26,35]
private def N26 : List ℕ := [8,17,23,32]
private def P27 : List ℕ := [0,1,2,3,4,5,6,7,8,27,28,29,30,31,32,33,34,35]
private def N27 : List ℕ := [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
private def P28 : List ℕ := [0,3,6,11,14,17,20,23,26,27,30,33]
private def N28 : List ℕ := [2,5,8,9,12,15,18,21,24,29,32,35]
private def P29 : List ℕ := [1,4,7,11,14,17,20,23,26,28,31,34]
private def N29 : List ℕ := [2,5,8,10,13,16,19,22,25,29,32,35]
private def P30 : List ℕ := [0,15,24,27]
private def N30 : List ℕ := [6,9,18,33]
private def P31 : List ℕ := [3,15,24,30]
private def N31 : List ℕ := [6,12,21,33]
private def P32 : List ℕ := [1,16,25,28]
private def N32 : List ℕ := [7,10,19,34]
private def P33 : List ℕ := [4,16,25,31]
private def N33 : List ℕ := [7,13,22,34]
private def P34 : List ℕ := [2,17,26,29]
private def N34 : List ℕ := [8,11,20,35]
private def P35 : List ℕ := [5,17,26,32]
private def N35 : List ℕ := [8,14,23,35]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 36, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.2.1.re = ∑ c ∈ range 36, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.2.1.im = ∑ c ∈ range 36, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.1.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.1.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.1.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.1.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 36, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).1.2.2.1.re = ∑ c ∈ range 36, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).1.2.2.1.im = ∑ c ∈ range 36, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).1.2.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).1.2.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).1.2.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).1.2.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).1.2.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).1.2.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 36, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).2.1.2.1.re = ∑ c ∈ range 36, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P19, N19, List.sum_cons]; ring
private theorem fl20 (u : ℕ → S) : (fw u).2.1.2.1.im = ∑ c ∈ range 36, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P20, N20, List.sum_cons]; ring
private theorem fl21 (u : ℕ → S) : (fw u).2.1.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P21, N21, List.sum_cons]; ring
private theorem fl22 (u : ℕ → S) : (fw u).2.1.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P22, N22, List.sum_cons]; ring
private theorem fl23 (u : ℕ → S) : (fw u).2.1.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P23, N23, List.sum_cons]; ring
private theorem fl24 (u : ℕ → S) : (fw u).2.1.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P24, N24, List.sum_cons]; ring
private theorem fl25 (u : ℕ → S) : (fw u).2.1.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P25, N25, List.sum_cons]; ring
private theorem fl26 (u : ℕ → S) : (fw u).2.1.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P26, N26, List.sum_cons]; ring
private theorem fl27 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 36, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P27, N27, List.sum_cons]; ring
private theorem fl28 (u : ℕ → S) : (fw u).2.2.2.1.re = ∑ c ∈ range 36, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P28, N28, List.sum_cons]; ring
private theorem fl29 (u : ℕ → S) : (fw u).2.2.2.1.im = ∑ c ∈ range 36, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P29, N29, List.sum_cons]; ring
private theorem fl30 (u : ℕ → S) : (fw u).2.2.2.2.c0.re = ∑ c ∈ range 36, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P30, N30, List.sum_cons]; ring
private theorem fl31 (u : ℕ → S) : (fw u).2.2.2.2.c0.im = ∑ c ∈ range 36, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P31, N31, List.sum_cons]; ring
private theorem fl32 (u : ℕ → S) : (fw u).2.2.2.2.c1.re = ∑ c ∈ range 36, (sgn 5 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P32, N32, List.sum_cons]; ring
private theorem fl33 (u : ℕ → S) : (fw u).2.2.2.2.c1.im = ∑ c ∈ range 36, (sgn 6 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P33, N33, List.sum_cons]; ring
private theorem fl34 (u : ℕ → S) : (fw u).2.2.2.2.c2.re = ∑ c ∈ range 36, (sgn 7 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P34, N34, List.sum_cons]; ring
private theorem fl35 (u : ℕ → S) : (fw u).2.2.2.2.c2.im = ∑ c ∈ range 36, (sgn 8 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage9, P35, N35, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 36 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab

private def get_Cyc9 (x : X6C ℕ) : ℕ → ℕ | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1.1 | 3 => x.2.1.2 | 4 => x.2.2.1 | 5 => x.2.2.2 | _ => 0

private def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
private noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk0 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB1Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2))
private noncomputable def initB1 : (ℕ × ℕ) := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk1 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB1) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB1) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB2Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P3) (sumL r N3), sb (24 * len 2) (sumL r P4) (sumL r N4)), (sb (24 * len 2) (sumL r P5) (sumL r N5), sb (24 * len 2) (sumL r P6) (sumL r N6)), (sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8)))
private noncomputable def initB2 : X6C ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB2 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b2GetLW (i : ℕ) : LeafWin := b2LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2F0 : { r : List (ℕ × ℕ) // r = finChunk b2GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b2GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b2F1 : { r : List (ℕ × ℕ) // r = finChunk b2GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b2GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB3Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P9) (sumL r N9)
private noncomputable def initB3 : ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk3 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB3) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB4Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P10) (sumL r N10), sb (24 * len 2) (sumL r P11) (sumL r N11))
private noncomputable def initB4 : (ℕ × ℕ) := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P12) (sumL r N12), sb (24 * len 2) (sumL r P13) (sumL r N13)), (sb (24 * len 2) (sumL r P14) (sumL r N14), sb (24 * len 2) (sumL r P15) (sumL r N15)), (sb (24 * len 2) (sumL r P16) (sumL r N16), sb (24 * len 2) (sumL r P17) (sumL r N17)))
private noncomputable def initB5 : X6C ℕ := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB5 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5GetLW (i : ℕ) : LeafWin := b5LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P18) (sumL r N18)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P19) (sumL r N19), sb (24 * len 2) (sumL r P20) (sumL r N20))
private noncomputable def initB7 : (ℕ × ℕ) := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk7 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB7) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB8Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P21) (sumL r N21), sb (24 * len 2) (sumL r P22) (sumL r N22)), (sb (24 * len 2) (sumL r P23) (sumL r N23), sb (24 * len 2) (sumL r P24) (sumL r N24)), (sb (24 * len 2) (sumL r P25) (sumL r N25), sb (24 * len 2) (sumL r P26) (sumL r N26)))
private noncomputable def initB8 : X6C ℕ := initB8Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b8LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB8 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB8 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b8GetLW (i : ℕ) : LeafWin := b8LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b8F0 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b8F1 : { r : List (ℕ × ℕ) // r = finChunk b8GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b8GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB9Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P27) (sumL r N27)
private noncomputable def initB9 : ℕ := initB9Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk9 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB9) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB10Fn (r : ℕ → ℕ) : (ℕ × ℕ) := (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29))
private noncomputable def initB10 : (ℕ × ℕ) := initB10Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk10 : { r : ℕ // r = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB10) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB11Fn (r : ℕ → ℕ) : X6C ℕ := ((sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31)), (sb (24 * len 2) (sumL r P32) (sumL r N32), sb (24 * len 2) (sumL r P33) (sumL r N33)), (sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35)))
private noncomputable def initB11 : X6C ℕ := initB11Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11LW : { r : List LeafWin // r = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB11 } := by refine ⟨?v, haveI _x : ?v = runLW (fun N => q9Ops (natOpsZ N)) 6 get_Cyc9 initB11 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b11GetLW (i : ℕ) : LeafWin := b11LW.1.getD i dLW
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F0 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b11F1 : { r : List (ℕ × ℕ) // r = finChunk b11GetLW 4 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b11GetLW 4 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
noncomputable def fullLo_0 : ℕ := (blkL blk0.1 0)
noncomputable def fullHi_0 : ℕ := (blkH blk0.1 0)
noncomputable def fullLo_1 : ℕ := (blkL blk1.1 0)
noncomputable def fullHi_1 : ℕ := (blkH blk1.1 0)
noncomputable def fullLo_2 : ℕ := (blkL blk1.1 1)
noncomputable def fullHi_2 : ℕ := (blkH blk1.1 1)
noncomputable def fullLo_3 : ℕ := (g1 b2F0.1 0)
noncomputable def fullHi_3 : ℕ := (g2 b2F0.1 0)
noncomputable def fullLo_4 : ℕ := (g1 b2F0.1 1)
noncomputable def fullHi_4 : ℕ := (g2 b2F0.1 1)
noncomputable def fullLo_5 : ℕ := (g1 b2F0.1 2)
noncomputable def fullHi_5 : ℕ := (g2 b2F0.1 2)
noncomputable def fullLo_6 : ℕ := (g1 b2F0.1 3)
noncomputable def fullHi_6 : ℕ := (g2 b2F0.1 3)
noncomputable def fullLo_7 : ℕ := (g1 b2F1.1 0)
noncomputable def fullHi_7 : ℕ := (g2 b2F1.1 0)
noncomputable def fullLo_8 : ℕ := (g1 b2F1.1 1)
noncomputable def fullHi_8 : ℕ := (g2 b2F1.1 1)
noncomputable def fullLo_9 : ℕ := (blkL blk3.1 0)
noncomputable def fullHi_9 : ℕ := (blkH blk3.1 0)
noncomputable def fullLo_10 : ℕ := (blkL blk4.1 0)
noncomputable def fullHi_10 : ℕ := (blkH blk4.1 0)
noncomputable def fullLo_11 : ℕ := (blkL blk4.1 1)
noncomputable def fullHi_11 : ℕ := (blkH blk4.1 1)
noncomputable def fullLo_12 : ℕ := (g1 b5F0.1 0)
noncomputable def fullHi_12 : ℕ := (g2 b5F0.1 0)
noncomputable def fullLo_13 : ℕ := (g1 b5F0.1 1)
noncomputable def fullHi_13 : ℕ := (g2 b5F0.1 1)
noncomputable def fullLo_14 : ℕ := (g1 b5F0.1 2)
noncomputable def fullHi_14 : ℕ := (g2 b5F0.1 2)
noncomputable def fullLo_15 : ℕ := (g1 b5F0.1 3)
noncomputable def fullHi_15 : ℕ := (g2 b5F0.1 3)
noncomputable def fullLo_16 : ℕ := (g1 b5F1.1 0)
noncomputable def fullHi_16 : ℕ := (g2 b5F1.1 0)
noncomputable def fullLo_17 : ℕ := (g1 b5F1.1 1)
noncomputable def fullHi_17 : ℕ := (g2 b5F1.1 1)
noncomputable def fullLo_18 : ℕ := (blkL blk6.1 0)
noncomputable def fullHi_18 : ℕ := (blkH blk6.1 0)
noncomputable def fullLo_19 : ℕ := (blkL blk7.1 0)
noncomputable def fullHi_19 : ℕ := (blkH blk7.1 0)
noncomputable def fullLo_20 : ℕ := (blkL blk7.1 1)
noncomputable def fullHi_20 : ℕ := (blkH blk7.1 1)
noncomputable def fullLo_21 : ℕ := (g1 b8F0.1 0)
noncomputable def fullHi_21 : ℕ := (g2 b8F0.1 0)
noncomputable def fullLo_22 : ℕ := (g1 b8F0.1 1)
noncomputable def fullHi_22 : ℕ := (g2 b8F0.1 1)
noncomputable def fullLo_23 : ℕ := (g1 b8F0.1 2)
noncomputable def fullHi_23 : ℕ := (g2 b8F0.1 2)
noncomputable def fullLo_24 : ℕ := (g1 b8F0.1 3)
noncomputable def fullHi_24 : ℕ := (g2 b8F0.1 3)
noncomputable def fullLo_25 : ℕ := (g1 b8F1.1 0)
noncomputable def fullHi_25 : ℕ := (g2 b8F1.1 0)
noncomputable def fullLo_26 : ℕ := (g1 b8F1.1 1)
noncomputable def fullHi_26 : ℕ := (g2 b8F1.1 1)
noncomputable def fullLo_27 : ℕ := (blkL blk9.1 0)
noncomputable def fullHi_27 : ℕ := (blkH blk9.1 0)
noncomputable def fullLo_28 : ℕ := (blkL blk10.1 0)
noncomputable def fullHi_28 : ℕ := (blkH blk10.1 0)
noncomputable def fullLo_29 : ℕ := (blkL blk10.1 1)
noncomputable def fullHi_29 : ℕ := (blkH blk10.1 1)
noncomputable def fullLo_30 : ℕ := (g1 b11F0.1 0)
noncomputable def fullHi_30 : ℕ := (g2 b11F0.1 0)
noncomputable def fullLo_31 : ℕ := (g1 b11F0.1 1)
noncomputable def fullHi_31 : ℕ := (g2 b11F0.1 1)
noncomputable def fullLo_32 : ℕ := (g1 b11F0.1 2)
noncomputable def fullHi_32 : ℕ := (g2 b11F0.1 2)
noncomputable def fullLo_33 : ℕ := (g1 b11F0.1 3)
noncomputable def fullHi_33 : ℕ := (g2 b11F0.1 3)
noncomputable def fullLo_34 : ℕ := (g1 b11F1.1 0)
noncomputable def fullHi_34 : ℕ := (g2 b11F1.1 0)
noncomputable def fullLo_35 : ℕ := (g1 b11F1.1 1)
noncomputable def fullHi_35 : ℕ := (g2 b11F1.1 1)

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q76 lastLoV_q76) fun loTab =>
  bindZ (buildLinTabS hiLineW_q76 lastHiV_q76) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (blkL blk1.1 0), (blkL blk1.1 1), (g1 b2F0.1 0), (g1 b2F0.1 1), (g1 b2F0.1 2), (g1 b2F0.1 3), (g1 b2F1.1 0), (g1 b2F1.1 1), (blkL blk3.1 0), (blkL blk4.1 0), (blkL blk4.1 1), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (g1 b5F1.1 0), (g1 b5F1.1 1), (blkL blk6.1 0), (blkL blk7.1 0), (blkL blk7.1 1), (g1 b8F0.1 0), (g1 b8F0.1 1), (g1 b8F0.1 2), (g1 b8F0.1 3), (g1 b8F1.1 0), (g1 b8F1.1 1), (blkL blk9.1 0), (blkL blk10.1 0), (blkL blk10.1 1), (g1 b11F0.1 0), (g1 b11F0.1 1), (g1 b11F0.1 2), (g1 b11F0.1 3), (g1 b11F1.1 0), (g1 b11F1.1 1)⟩ ⟨(blkH blk0.1 0), (blkH blk1.1 0), (blkH blk1.1 1), (g2 b2F0.1 0), (g2 b2F0.1 1), (g2 b2F0.1 2), (g2 b2F0.1 3), (g2 b2F1.1 0), (g2 b2F1.1 1), (blkH blk3.1 0), (blkH blk4.1 0), (blkH blk4.1 1), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (g2 b5F1.1 0), (g2 b5F1.1 1), (blkH blk6.1 0), (blkH blk7.1 0), (blkH blk7.1 1), (g2 b8F0.1 0), (g2 b8F0.1 1), (g2 b8F0.1 2), (g2 b8F0.1 3), (g2 b8F1.1 0), (g2 b8F1.1 1), (blkH blk9.1 0), (blkH blk10.1 0), (blkH blk10.1 1), (g2 b11F0.1 0), (g2 b11F0.1 1), (g2 b11F0.1 2), (g2 b11F0.1 3), (g2 b11F1.1 0), (g2 b11F1.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

def G : GroupSpec 76 :=
  mkGroupSpec 36 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 36, res c < 76 := G.res_lt
private theorem dl_spec_all : ∀ r < 76, r.Coprime 76 → dl r < 36 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 9 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 36) :
    rowExp c = packed 24 n1 (fun i => count 76 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 36 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsA.length ∧ unitSlotsA.getD (slotIdx.getD j 0) 0 = 0 + res j)) = true := by decide
  have hm := (allRange_eq 6 36 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowA_eq_packed (slotIdx.getD c 0) 76 0 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q76 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 36) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 76 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 36, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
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

theorem tpair_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 0 0 0) fullLo_0 fullHi_0 := (block0_sound hM96)
theorem tpair_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 1 0 0) fullLo_1 fullHi_1 := (block1_sound hM96).1
theorem tpair_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 2 0 0) fullLo_2 fullHi_2 := (block1_sound hM96).2
theorem tpair_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 3 0 0) fullLo_3 fullHi_3 := (block2_sound hM96).1
theorem tpair_4 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 4 0 0) fullLo_4 fullHi_4 := (block2_sound hM96).2.1
theorem tpair_5 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 5 0 0) fullLo_5 fullHi_5 := (block2_sound hM96).2.2.1
theorem tpair_6 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 6 0 0) fullLo_6 fullHi_6 := (block2_sound hM96).2.2.2.1
theorem tpair_7 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 7 0 0) fullLo_7 fullHi_7 := (block2_sound hM96).2.2.2.2.1
theorem tpair_8 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 8 0 0) fullLo_8 fullHi_8 := (block2_sound hM96).2.2.2.2.2
theorem tpair_9 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 0 1 0) fullLo_9 fullHi_9 := (block3_sound hM96)
theorem tpair_10 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 1 1 0) fullLo_10 fullHi_10 := (block4_sound hM96).1
theorem tpair_11 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 2 1 0) fullLo_11 fullHi_11 := (block4_sound hM96).2
theorem tpair_12 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 3 1 0) fullLo_12 fullHi_12 := (block5_sound hM96).1
theorem tpair_13 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 4 1 0) fullLo_13 fullHi_13 := (block5_sound hM96).2.1
theorem tpair_14 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 5 1 0) fullLo_14 fullHi_14 := (block5_sound hM96).2.2.1
theorem tpair_15 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 6 1 0) fullLo_15 fullHi_15 := (block5_sound hM96).2.2.2.1
theorem tpair_16 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 7 1 0) fullLo_16 fullHi_16 := (block5_sound hM96).2.2.2.2.1
theorem tpair_17 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 8 1 0) fullLo_17 fullHi_17 := (block5_sound hM96).2.2.2.2.2
theorem tpair_18 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 0 0 1) fullLo_18 fullHi_18 := (block6_sound hM96)
theorem tpair_19 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 1 0 1) fullLo_19 fullHi_19 := (block7_sound hM96).1
theorem tpair_20 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 2 0 1) fullLo_20 fullHi_20 := (block7_sound hM96).2
theorem tpair_21 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 3 0 1) fullLo_21 fullHi_21 := (block8_sound hM96).1
theorem tpair_22 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 4 0 1) fullLo_22 fullHi_22 := (block8_sound hM96).2.1
theorem tpair_23 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 5 0 1) fullLo_23 fullHi_23 := (block8_sound hM96).2.2.1
theorem tpair_24 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 6 0 1) fullLo_24 fullHi_24 := (block8_sound hM96).2.2.2.1
theorem tpair_25 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 7 0 1) fullLo_25 fullHi_25 := (block8_sound hM96).2.2.2.2.1
theorem tpair_26 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 8 0 1) fullLo_26 fullHi_26 := (block8_sound hM96).2.2.2.2.2
theorem tpair_27 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 0 1 1) fullLo_27 fullHi_27 := (block9_sound hM96)
theorem tpair_28 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 1 1 1) fullLo_28 fullHi_28 := (block10_sound hM96).1
theorem tpair_29 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 2 1 1) fullLo_29 fullHi_29 := (block10_sound hM96).2
theorem tpair_30 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 3 1 1) fullLo_30 fullHi_30 := (block11_sound hM96).1
theorem tpair_31 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 4 1 1) fullLo_31 fullHi_31 := (block11_sound hM96).2.1
theorem tpair_32 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 5 1 1) fullLo_32 fullHi_32 := (block11_sound hM96).2.2.1
theorem tpair_33 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 6 1 1) fullLo_33 fullHi_33 := (block11_sound hM96).2.2.2.1
theorem tpair_34 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 7 1 1) fullLo_34 fullHi_34 := (block11_sound hM96).2.2.2.2.1
theorem tpair_35 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) : tPair G M96 (sgn 8 1 1) fullLo_35 fullHi_35 := (block11_sound hM96).2.2.2.2.2

private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 76) (hc : a.Coprime 76) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q76 lastLoV_q76))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q76 lastHiV_q76))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 76 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 76 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 76 a x - (x : ℝ) / ((76 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 36 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (76 : ℕ).totient = 36 := by decide
  have habs : ∀ k < nodes, |((76 : ℕ).totient : ℤ) * shortLoGen 76 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((76 : ℕ).totient : ℤ) * shortHiGen 76 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 76 36 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((76 : ℕ).totient : ℤ) * shortLoGen 76 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 36 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((76 : ℕ).totient : ℤ) * shortHiGen 76 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 36 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((76 : ℕ).totient : ℤ) * shortLoGen 76 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((76 : ℕ).totient : ℤ) * shortHiGen 76 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 2 76 33 8 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 76 B0 logBin a (4 * (start + k))) (shortHiGen 76 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 76 : ℝ) * A27AIntegerNode.psi 76 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 76) (E := 33) (E0 := 8) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 76 B0 a _).1, (shortBox16_eq 76 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q76
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 76) (E := 33) (E0 := 8) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q76 {a x : ℕ} (ha : a < 76) (hc : a.Coprime 76) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 76 a x - (x : ℝ) / ((76 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 76 a x - (x : ℝ) / ((76 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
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
      checkAll (buildLinTabS loLineW_q76 lastLoV_q76) (buildLinTabS hiLineW_q76 lastHiV_q76) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩ = true →
      |A27AIntegerNode.psi 76 a x - (x : ℝ) / ((76 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 76 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 76 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩ hM96 ha hc hx10 hx11 linSpec_q76.1 linSpec_q76.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a1.1.trans (fl1 uL).symm)) ((a2.1.trans (fl2 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a3.1.trans (fl3 uL).symm)) ((a4.1.trans (fl4 uL).symm))) (QuadraticAlgebra.ext ((a5.1.trans (fl5 uL).symm)) ((a6.1.trans (fl6 uL).symm))) (QuadraticAlgebra.ext ((a7.1.trans (fl7 uL).symm)) ((a8.1.trans (fl8 uL).symm)))))) (Prod.ext ((a9.1.trans (fl9 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.1.trans (fl10 uL).symm)) ((a11.1.trans (fl11 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a12.1.trans (fl12 uL).symm)) ((a13.1.trans (fl13 uL).symm))) (QuadraticAlgebra.ext ((a14.1.trans (fl14 uL).symm)) ((a15.1.trans (fl15 uL).symm))) (QuadraticAlgebra.ext ((a16.1.trans (fl16 uL).symm)) ((a17.1.trans (fl17 uL).symm))))))) (Prod.ext (Prod.ext ((a18.1.trans (fl18 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a19.1.trans (fl19 uL).symm)) ((a20.1.trans (fl20 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a21.1.trans (fl21 uL).symm)) ((a22.1.trans (fl22 uL).symm))) (QuadraticAlgebra.ext ((a23.1.trans (fl23 uL).symm)) ((a24.1.trans (fl24 uL).symm))) (QuadraticAlgebra.ext ((a25.1.trans (fl25 uL).symm)) ((a26.1.trans (fl26 uL).symm)))))) (Prod.ext ((a27.1.trans (fl27 uL).symm)) (Prod.ext (QuadraticAlgebra.ext ((a28.1.trans (fl28 uL).symm)) ((a29.1.trans (fl29 uL).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a30.1.trans (fl30 uL).symm)) ((a31.1.trans (fl31 uL).symm))) (QuadraticAlgebra.ext ((a32.1.trans (fl32 uL).symm)) ((a33.1.trans (fl33 uL).symm))) (QuadraticAlgebra.ext ((a34.1.trans (fl34 uL).symm)) ((a35.1.trans (fl35 uL).symm)))))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a1.2.trans (fl1 uH).symm)) ((a2.2.trans (fl2 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a3.2.trans (fl3 uH).symm)) ((a4.2.trans (fl4 uH).symm))) (QuadraticAlgebra.ext ((a5.2.trans (fl5 uH).symm)) ((a6.2.trans (fl6 uH).symm))) (QuadraticAlgebra.ext ((a7.2.trans (fl7 uH).symm)) ((a8.2.trans (fl8 uH).symm)))))) (Prod.ext ((a9.2.trans (fl9 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a10.2.trans (fl10 uH).symm)) ((a11.2.trans (fl11 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a12.2.trans (fl12 uH).symm)) ((a13.2.trans (fl13 uH).symm))) (QuadraticAlgebra.ext ((a14.2.trans (fl14 uH).symm)) ((a15.2.trans (fl15 uH).symm))) (QuadraticAlgebra.ext ((a16.2.trans (fl16 uH).symm)) ((a17.2.trans (fl17 uH).symm))))))) (Prod.ext (Prod.ext ((a18.2.trans (fl18 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a19.2.trans (fl19 uH).symm)) ((a20.2.trans (fl20 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a21.2.trans (fl21 uH).symm)) ((a22.2.trans (fl22 uH).symm))) (QuadraticAlgebra.ext ((a23.2.trans (fl23 uH).symm)) ((a24.2.trans (fl24 uH).symm))) (QuadraticAlgebra.ext ((a25.2.trans (fl25 uH).symm)) ((a26.2.trans (fl26 uH).symm)))))) (Prod.ext ((a27.2.trans (fl27 uH).symm)) (Prod.ext (QuadraticAlgebra.ext ((a28.2.trans (fl28 uH).symm)) ((a29.2.trans (fl29 uH).symm))) (CubicAlgebra.ext (QuadraticAlgebra.ext ((a30.2.trans (fl30 uH).symm)) ((a31.2.trans (fl31 uH).symm))) (QuadraticAlgebra.ext ((a32.2.trans (fl32 uH).symm)) ((a33.2.trans (fl33 uH).symm))) (QuadraticAlgebra.ext ((a34.2.trans (fl34 uH).symm)) ((a35.2.trans (fl35 uH).symm)))))))) hchk
  exact hwrap (blkL blk0.1 0) (blkL blk1.1 0) (blkL blk1.1 1) (g1 b2F0.1 0) (g1 b2F0.1 1) (g1 b2F0.1 2) (g1 b2F0.1 3) (g1 b2F1.1 0) (g1 b2F1.1 1) (blkL blk3.1 0) (blkL blk4.1 0) (blkL blk4.1 1) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (g1 b5F1.1 0) (g1 b5F1.1 1) (blkL blk6.1 0) (blkL blk7.1 0) (blkL blk7.1 1) (g1 b8F0.1 0) (g1 b8F0.1 1) (g1 b8F0.1 2) (g1 b8F0.1 3) (g1 b8F1.1 0) (g1 b8F1.1 1) (blkL blk9.1 0) (blkL blk10.1 0) (blkL blk10.1 1) (g1 b11F0.1 0) (g1 b11F0.1 1) (g1 b11F0.1 2) (g1 b11F0.1 3) (g1 b11F1.1 0) (g1 b11F1.1 1) (blkH blk0.1 0) (blkH blk1.1 0) (blkH blk1.1 1) (g2 b2F0.1 0) (g2 b2F0.1 1) (g2 b2F0.1 2) (g2 b2F0.1 3) (g2 b2F1.1 0) (g2 b2F1.1 1) (blkH blk3.1 0) (blkH blk4.1 0) (blkH blk4.1 1) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (g2 b5F1.1 0) (g2 b5F1.1 1) (blkH blk6.1 0) (blkH blk7.1 0) (blkH blk7.1 1) (g2 b8F0.1 0) (g2 b8F0.1 1) (g2 b8F0.1 2) (g2 b8F0.1 3) (g2 b8F1.1 0) (g2 b8F1.1 1) (blkH blk9.1 0) (blkH blk10.1 0) (blkH blk10.1 1) (g2 b11F0.1 0) (g2 b11F0.1 1) (g2 b11F0.1 2) (g2 b11F0.1 3) (g2 b11F1.1 0) (g2 b11F1.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hv

end Q76

theorem bound_q76 {a x : ℕ} (ha : a < 76) (hc : a.Coprime 76) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 76 a x - (x : ℝ) / ((76 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q76.bound_q76 ha hc hx10 hx11

end
end A27AMod76
