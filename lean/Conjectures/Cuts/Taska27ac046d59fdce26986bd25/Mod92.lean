import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Tree
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D10

namespace A27AMod92
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale16Edges A27AModCommon A27AHist16

noncomputable section
deriving instance DecidableEq for LevelWin
private abbrev sqE := @A27AModCommon.seqN_eq

private def loLineW_q92 : ℕ := A27AModData.loLineW_q92
private def hiLineW_q92 : ℕ := A27AModData.hiLineW_q92
private def lastLoV_q92 : ℕ := 77371248585106102739684166
private def lastHiV_q92 : ℕ := 77371248587690062216537424

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkLast_ok : chkLastS 1 1 30 5 44 regW39 lastLoV_q92 lastHiV_q92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_0 : chkChunkS 7 74 0 1 1 30 5 44 regW39 loLineW_q92 hiLineW_q92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_1 : chkChunkS 7 74 74 1 1 30 5 44 regW39 loLineW_q92 hiLineW_q92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_2 : chkChunkS 7 74 148 1 1 30 5 44 regW39 loLineW_q92 hiLineW_q92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev chkBlk_3 : chkChunkS 7 73 222 1 1 30 5 44 regW39 loLineW_q92 hiLineW_q92 = true := by decide +kernel

private theorem chkBlk_all : ∀ b < nBlks, chkBlkS 1 1 30 5 44 regW39 loLineW_q92 hiLineW_q92 b = true := by
  intro b hb; dsimp only [nBlks] at hb
  by_cases h0 : b < 74
  · exact chkChunkS_elim (by decide) chkBlk_0 b (by omega) (by omega)
  by_cases h1 : b < 148
  · exact chkChunkS_elim (by decide) chkBlk_1 b (by omega) (by omega)
  by_cases h2 : b < 222
  · exact chkChunkS_elim (by decide) chkBlk_2 b (by omega) (by omega)
  exact chkChunkS_elim (by decide) chkBlk_3 b (by omega) (by omega)

private theorem linSpec_q92 : LinSpec 92 30 5 loLineW_q92 hiLineW_q92 lastLoV_q92 lastHiV_q92 (fun k => (allNonzeroDivs B0 (nodeX k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (fun k => (center B0 (nodeX k)).lo) (fun k => (center B0 (nodeX k)).hi) :=
  linSpecS (q := 92) (qMulV := 1) (cMulV := 1) (E := 30) (E0 := 5) (phi := 44)
    (regW := regW39) (loLineW := loLineW_q92) (hiLineW := hiLineW_q92) (lastLoV := lastLoV_q92) (lastHiV := lastHiV_q92)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (ceLoF := fun k => (center B0 (nodeX k)).lo) (ceHiF := fun k => (center B0 (nodeX k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    chkBlk_all chkLast_ok

namespace Q92

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 92
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 3 31 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 5 37 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 7 79 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 13 85 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 11 67 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 17 65 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 92 19 63 rank6Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 32 14 92 125580 [3, 5, 7, 13] 576 469116 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 92) (t : ℝ) :
    A27ADensity.points 92 (2 * A27ALogShort.wheel) a t = A27ADensity.points 92 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 2 ∣ 92)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 92 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (92 : ℕ).totient)) (30 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 92 92 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 92 276 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 92 1380 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 92 9660 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 79) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 92 125580 rank4Q :=
    A27AEndpointRank.extend (p := 13) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have hb0 : A27ADensity.ErrorBound 92 125580 ((576 : ℝ) / 125580) ((469116 : ℝ) / 125580) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h4
      (fastScanW_sound (W := 32) (d := 14) (ps := [3, 5, 7, 13]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h4 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 11) (by decide : (11 : ℕ).Coprime 125580)
    (by decide : (11 : ℕ).Coprime 92) (by decide +kernel : A27ADensity.Invertible 92 11) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 17) (by decide : (17 : ℕ).Coprime 1381380)
    (by decide : (17 : ℕ).Coprime 92) (by decide +kernel : A27ADensity.Invertible 92 17) hb1
  have hb3 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 23483460)
    (by decide : (19 : ℕ).Coprime 92) (by decide +kernel : A27ADensity.Invertible 92 19) hb2
  have hW : 23483460 * 19 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at hb3
  have hphi : (92 : ℕ).totient = 44 := by decide
  have hrho : ((576 : ℝ) / 125580) * (1 - 1 / (11 : ℝ)) * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (92 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (2 * (((469116 : ℝ) / 125580)))) ≤ (30 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb3 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 92).all fun a => !decide (a.Coprime 92) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 44) : ℕ) : ℤ) * (rank7Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 5 * (A27ALogShort.wheel * 44))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 92 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (92 : ℕ).totient)) (5 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 92 92 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 92 276 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 92 1380 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 92 9660 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 79) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 92 125580 rank4Q :=
    A27AEndpointRank.extend (p := 13) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 92 1381380 rank5Q :=
    A27AEndpointRank.extend (p := 11) (z := 67) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 92 23483460 rank6Q :=
    A27AEndpointRank.extend (p := 17) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 92 446185740 rank7Q :=
    A27AEndpointRank.extend (p := 19) (z := 63) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have hW : 446185740 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at h7
  have hrw : A27AEndpointRank.RankCorrect 92 A27ALogShort.wheel rank7Q := fun a ha hc n => by
    have h := h7 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 44)) (E0 := 5) (by decide) hrw ep_ok
  have hphi : (92 : ℕ).totient = 44 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private def resList : List ℕ := [1, 25, 73, 77, 85, 9, 41, 13, 49, 29, 81, 45, 21, 65, 61, 53, 37, 5, 33, 89, 17, 57, 47, 71, 27, 31, 39, 55, 87, 59, 3, 75, 35, 91, 67, 19, 15, 7, 83, 51, 79, 43, 63, 11]
private def dlList : List ℕ := [0, 0, 0, 30, 0, 17, 0, 37, 0, 5, 0, 43, 0, 7, 0, 36, 0, 20, 0, 35, 0, 12, 0, 0, 0, 1, 0, 24, 0, 9, 0, 25, 0, 18, 0, 32, 0, 16, 0, 26, 0, 6, 0, 41, 0, 11, 0, 22, 0, 8, 0, 39, 0, 15, 0, 27, 0, 21, 0, 29, 0, 14, 0, 42, 0, 13, 0, 34, 0, 0, 0, 23, 0, 2, 0, 31, 0, 3, 0, 40, 0, 10, 0, 38, 0, 4, 0, 28, 0, 19, 0, 33]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := ((a % 11 + b % 11) % 11) + 11 * (((a / 11) % 2 + (b / 11) % 2) % 2) + 22 * ((a / 22 + b / 22) % 2)
private def cdivQ : ℕ → ℕ → ℕ := cdivP 11 (cdivP 2 (cdivP 2 ((fun _ _ => 0))))
private abbrev Out (S : Type) [CommRing S] := T2 (T2 (T11 (S)))
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage11 _) (comp (stage2 _) (comp (stage2 _) (unitTf (Out S))))
private def sgn (a0 a1 a2 c : ℕ) : ℤ := e11 a0 (c % 11) * e2 a1 ((c / 11) % 2) * e2 a2 (c / 22)
private theorem sgn_abs (a0 a1 a2 c : ℕ) (h0 : a0 < 11) (h1 : a1 < 2) (h2 : a2 < 2) (hc : c < 44) :
    |sgn a0 a1 a2 c| ≤ 1 := by
  unfold sgn
  have h0' : |e11 a0 (c % 11)| ≤ 1 := e11_abs a0 h0 _ (Nat.mod_lt _ (by decide))
  have h1' : |e2 a1 ((c / 11) % 2)| ≤ 1 := e2_abs a1 h1 _ (Nat.mod_lt _ (by decide))
  have h2' : |e2 a2 (c / 22)| ≤ 1 := e2_abs a2 h2 _ (by omega)
  rw [abs_mul, abs_mul]
  have h01 : |e11 a0 (c % 11)| * |e2 a1 ((c / 11) % 2)| ≤ 1 := by nlinarith [abs_nonneg (e11 a0 (c % 11))]
  nlinarith [abs_nonneg (e2 a2 (c / 22)), mul_nonneg (abs_nonneg (e11 a0 (c % 11))) (abs_nonneg (e2 a1 ((c / 11) % 2)))]
private def slotIdx : List ℕ := [76, 87, 110, 112, 116, 80, 95, 82, 99, 89, 114, 97, 86, 107, 105, 101, 93, 78, 91, 118, 84, 103, 98, 109, 88, 90, 94, 102, 117, 104, 77, 111, 92, 119, 108, 85, 83, 79, 115, 100, 113, 96, 106, 81]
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
  | _ => 0
private theorem rowExp_eq_raw : ∀ (c : ℕ), c < 44 → rowExp c = expRowA (slotIdx.getD c 0) := fun c hc => match c, hc with | 0, _ => er0.2 | 1, _ => er1.2 | 2, _ => er2.2 | 3, _ => er3.2 | 4, _ => er4.2 | 5, _ => er5.2 | 6, _ => er6.2 | 7, _ => er7.2 | 8, _ => er8.2 | 9, _ => er9.2 | 10, _ => er10.2 | 11, _ => er11.2 | 12, _ => er12.2 | 13, _ => er13.2 | 14, _ => er14.2 | 15, _ => er15.2 | 16, _ => er16.2 | 17, _ => er17.2 | 18, _ => er18.2 | 19, _ => er19.2 | 20, _ => er20.2 | 21, _ => er21.2 | 22, _ => er22.2 | 23, _ => er23.2 | 24, _ => er24.2 | 25, _ => er25.2 | 26, _ => er26.2 | 27, _ => er27.2 | 28, _ => er28.2 | 29, _ => er29.2 | 30, _ => er30.2 | 31, _ => er31.2 | 32, _ => er32.2 | 33, _ => er33.2 | 34, _ => er34.2 | 35, _ => er35.2 | 36, _ => er36.2 | 37, _ => er37.2 | 38, _ => er38.2 | 39, _ => er39.2 | 40, _ => er40.2 | 41, _ => er41.2 | 42, _ => er42.2 | 43, _ => er43.2 | _ + 44, h => absurd h (by omega)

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

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((((x.f0 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f1 : ℕ) : ZMod M96) | 1 => ((x.f2 : ℕ) : ZMod M96) | 2 => ((x.f3 : ℕ) : ZMod M96) | 3 => ((x.f4 : ℕ) : ZMod M96) | 4 => ((x.f5 : ℕ) : ZMod M96) | 5 => ((x.f6 : ℕ) : ZMod M96) | 6 => ((x.f7 : ℕ) : ZMod M96) | 7 => ((x.f8 : ℕ) : ZMod M96) | 8 => ((x.f9 : ℕ) : ZMod M96) | _ => ((x.f10 : ℕ) : ZMod M96)⟩), (((x.f11 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f12 : ℕ) : ZMod M96) | 1 => ((x.f13 : ℕ) : ZMod M96) | 2 => ((x.f14 : ℕ) : ZMod M96) | 3 => ((x.f15 : ℕ) : ZMod M96) | 4 => ((x.f16 : ℕ) : ZMod M96) | 5 => ((x.f17 : ℕ) : ZMod M96) | 6 => ((x.f18 : ℕ) : ZMod M96) | 7 => ((x.f19 : ℕ) : ZMod M96) | 8 => ((x.f20 : ℕ) : ZMod M96) | _ => ((x.f21 : ℕ) : ZMod M96)⟩)), ((((x.f22 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f23 : ℕ) : ZMod M96) | 1 => ((x.f24 : ℕ) : ZMod M96) | 2 => ((x.f25 : ℕ) : ZMod M96) | 3 => ((x.f26 : ℕ) : ZMod M96) | 4 => ((x.f27 : ℕ) : ZMod M96) | 5 => ((x.f28 : ℕ) : ZMod M96) | 6 => ((x.f29 : ℕ) : ZMod M96) | 7 => ((x.f30 : ℕ) : ZMod M96) | 8 => ((x.f31 : ℕ) : ZMod M96) | _ => ((x.f32 : ℕ) : ZMod M96)⟩), (((x.f33 : ℕ) : ZMod M96), ⟨fun i => match i.val with | 0 => ((x.f34 : ℕ) : ZMod M96) | 1 => ((x.f35 : ℕ) : ZMod M96) | 2 => ((x.f36 : ℕ) : ZMod M96) | 3 => ((x.f37 : ℕ) : ZMod M96) | 4 => ((x.f38 : ℕ) : ZMod M96) | 5 => ((x.f39 : ℕ) : ZMod M96) | 6 => ((x.f40 : ℕ) : ZMod M96) | 7 => ((x.f41 : ℕ) : ZMod M96) | 8 => ((x.f42 : ℕ) : ZMod M96) | _ => ((x.f43 : ℕ) : ZMod M96)⟩)))

private def E2_invOut (j a b : ℕ) : ℕ := if j = 0 then Nat.add a b else sb (96 * nodes) a b
private def invInner_invOut (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j : ℕ) : ℕ :=
  bindZ (Nat.add (Nat.add (Nat.add (y1) (y2)) (Nat.add (y3) (Nat.add (y4) (y5)))) (Nat.add (Nat.add (y6) (y7)) (Nat.add (y8) (Nat.add (y9) (y10))))) fun A => if j = 0 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y1))) (A) else if j = 1 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y2))) (A) else if j = 2 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y3))) (A) else if j = 3 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y4))) (A) else if j = 4 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y5))) (A) else if j = 5 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y6))) (A) else if j = 6 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y7))) (A) else if j = 7 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y8))) (A) else if j = 8 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y9))) (A) else if j = 9 then sb (96 * nodes) (Nat.add (y0) (Nat.mul 11 (y10))) (A) else sb (96 * nodes) (y0) (A)

private def invOut (x : OutN) (c : ℕ) : ℕ :=
  let j0 := c % 11; let j1 := c / 11 % 2; let j2 := c / 22
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f0 x.f22) (E2_invOut j2 x.f11 x.f33))) fun y0 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f1 x.f23) (E2_invOut j2 x.f12 x.f34))) fun y1 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f2 x.f24) (E2_invOut j2 x.f13 x.f35))) fun y2 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f3 x.f25) (E2_invOut j2 x.f14 x.f36))) fun y3 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f4 x.f26) (E2_invOut j2 x.f15 x.f37))) fun y4 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f5 x.f27) (E2_invOut j2 x.f16 x.f38))) fun y5 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f6 x.f28) (E2_invOut j2 x.f17 x.f39))) fun y6 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f7 x.f29) (E2_invOut j2 x.f18 x.f40))) fun y7 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f8 x.f30) (E2_invOut j2 x.f19 x.f41))) fun y8 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f9 x.f31) (E2_invOut j2 x.f20 x.f42))) fun y9 =>
  bindZ ((E2_invOut j1 (E2_invOut j2 x.f10 x.f32) (E2_invOut j2 x.f21 x.f43))) fun y10 =>
  invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j0

set_option maxHeartbeats 4000000 in
private theorem invInner_invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j : ℕ) (hj : j < 11) :
    ((invInner_invOut y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 j : ℕ) : ZMod M96) = (stage11 (ZMod M96)).inv ((y0 : ZMod M96), ⟨fun i => match i.val with | 0 => (y1 : ZMod M96) | 1 => (y2 : ZMod M96) | 2 => (y3 : ZMod M96) | 3 => (y4 : ZMod M96) | 4 => (y5 : ZMod M96) | 5 => (y6 : ZMod M96) | 6 => (y7 : ZMod M96) | 7 => (y8 : ZMod M96) | 8 => (y9 : ZMod M96) | _ => (y10 : ZMod M96)⟩) j := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hMul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  unfold invInner_invOut stage11 stagePrime
  generalize hAn : (Nat.add (Nat.add (Nat.add (y1) (y2)) (Nat.add (y3) (Nat.add (y4) (y5)))) (Nat.add (Nat.add (y6) (y7)) (Nat.add (y8) (Nat.add (y9) (y10))))) = An
  rw [bindZ_eq]
  have hA : ((An : ℕ) : ZMod M96) = ∑ i : Fin 10, match i.val with | 0 => (y1 : ZMod M96) | 1 => (y2 : ZMod M96) | 2 => (y3 : ZMod M96) | 3 => (y4 : ZMod M96) | 4 => (y5 : ZMod M96) | 5 => (y6 : ZMod M96) | 6 => (y7 : ZMod M96) | 7 => (y8 : ZMod M96) | 8 => (y9 : ZMod M96) | _ => (y10 : ZMod M96) := by
    rw [← hAn]; simp only [hAdd, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, Nat.cast_add]; ring
  dsimp only []; simp only [hAdd, hMul]
  interval_cases j <;> simp [sb_cast hM96, hA]

set_option maxHeartbeats 4000000 in
private theorem invOut_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * nodes)) (x : OutN) (c : ℕ) (hc : c < 44) :
    ((invOut x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hmod : c % 11 < 11 := Nat.mod_lt c (by decide)
  have hj1 : c / 11 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj2 : c / 22 < 2 := by omega
  have hdiv2 : c / 11 / 2 = c / 22 := Nat.div_div_eq_div_mul c 11 2
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOut E2_invOut tfQ comp unitTf castOut
  simp only [bindZ_eq, hAdd]
  have hn0 : (stage11 (ZMod M96)).n = 11 := rfl
  simp only [hn0]
  rw [invInner_invOut_cast hM96 _ _ _ _ _ _ _ _ _ _ _ (c % 11) hmod]
  congr 1
  unfold stage2
  simp only [hdiv2]
  interval_cases (c / 22) <;> interval_cases (c / 11 % 2) <;> (refine Prod.ext ?_ (CycP.ext fun i => by fin_cases i <;> simp [sb_cast hM96]); simp [sb_cast hM96])

private def P0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
private def P1 : List ℕ := [0,11,22,33]
private def N1 : List ℕ := [10,21,32,43]
private def P2 : List ℕ := [1,12,23,34]
private def N2 : List ℕ := [10,21,32,43]
private def P3 : List ℕ := [2,13,24,35]
private def N3 : List ℕ := [10,21,32,43]
private def P4 : List ℕ := [3,14,25,36]
private def N4 : List ℕ := [10,21,32,43]
private def P5 : List ℕ := [4,15,26,37]
private def N5 : List ℕ := [10,21,32,43]
private def P6 : List ℕ := [5,16,27,38]
private def N6 : List ℕ := [10,21,32,43]
private def P7 : List ℕ := [6,17,28,39]
private def N7 : List ℕ := [10,21,32,43]
private def P8 : List ℕ := [7,18,29,40]
private def N8 : List ℕ := [10,21,32,43]
private def P9 : List ℕ := [8,19,30,41]
private def N9 : List ℕ := [10,21,32,43]
private def P10 : List ℕ := [9,20,31,42]
private def N10 : List ℕ := [10,21,32,43]
private def P11 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,22,23,24,25,26,27,28,29,30,31,32]
private def N11 : List ℕ := [11,12,13,14,15,16,17,18,19,20,21,33,34,35,36,37,38,39,40,41,42,43]
private def P12 : List ℕ := [0,21,22,43]
private def N12 : List ℕ := [10,11,32,33]
private def P13 : List ℕ := [1,21,23,43]
private def N13 : List ℕ := [10,12,32,34]
private def P14 : List ℕ := [2,21,24,43]
private def N14 : List ℕ := [10,13,32,35]
private def P15 : List ℕ := [3,21,25,43]
private def N15 : List ℕ := [10,14,32,36]
private def P16 : List ℕ := [4,21,26,43]
private def N16 : List ℕ := [10,15,32,37]
private def P17 : List ℕ := [5,21,27,43]
private def N17 : List ℕ := [10,16,32,38]
private def P18 : List ℕ := [6,21,28,43]
private def N18 : List ℕ := [10,17,32,39]
private def P19 : List ℕ := [7,21,29,43]
private def N19 : List ℕ := [10,18,32,40]
private def P20 : List ℕ := [8,21,30,43]
private def N20 : List ℕ := [10,19,32,41]
private def P21 : List ℕ := [9,21,31,43]
private def N21 : List ℕ := [10,20,32,42]
private def P22 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]
private def N22 : List ℕ := [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
private def P23 : List ℕ := [0,11,32,43]
private def N23 : List ℕ := [10,21,22,33]
private def P24 : List ℕ := [1,12,32,43]
private def N24 : List ℕ := [10,21,23,34]
private def P25 : List ℕ := [2,13,32,43]
private def N25 : List ℕ := [10,21,24,35]
private def P26 : List ℕ := [3,14,32,43]
private def N26 : List ℕ := [10,21,25,36]
private def P27 : List ℕ := [4,15,32,43]
private def N27 : List ℕ := [10,21,26,37]
private def P28 : List ℕ := [5,16,32,43]
private def N28 : List ℕ := [10,21,27,38]
private def P29 : List ℕ := [6,17,32,43]
private def N29 : List ℕ := [10,21,28,39]
private def P30 : List ℕ := [7,18,32,43]
private def N30 : List ℕ := [10,21,29,40]
private def P31 : List ℕ := [8,19,32,43]
private def N31 : List ℕ := [10,21,30,41]
private def P32 : List ℕ := [9,20,32,43]
private def N32 : List ℕ := [10,21,31,42]
private def P33 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,33,34,35,36,37,38,39,40,41,42,43]
private def N33 : List ℕ := [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]
private def P34 : List ℕ := [0,21,32,33]
private def N34 : List ℕ := [10,11,22,43]
private def P35 : List ℕ := [1,21,32,34]
private def N35 : List ℕ := [10,12,23,43]
private def P36 : List ℕ := [2,21,32,35]
private def N36 : List ℕ := [10,13,24,43]
private def P37 : List ℕ := [3,21,32,36]
private def N37 : List ℕ := [10,14,25,43]
private def P38 : List ℕ := [4,21,32,37]
private def N38 : List ℕ := [10,15,26,43]
private def P39 : List ℕ := [5,21,32,38]
private def N39 : List ℕ := [10,16,27,43]
private def P40 : List ℕ := [6,21,32,39]
private def N40 : List ℕ := [10,17,28,43]
private def P41 : List ℕ := [7,21,32,40]
private def N41 : List ℕ := [10,18,29,43]
private def P42 : List ℕ := [8,21,32,41]
private def N42 : List ℕ := [10,19,30,43]
private def P43 : List ℕ := [9,21,32,42]
private def N43 : List ℕ := [10,20,31,43]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1.1.1 = ∑ c ∈ range 44, (sgn 0 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P0, List.sum_cons]; ring
private theorem fl1 (u : ℕ → S) : (fw u).1.1.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 0) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P1, N1, List.sum_cons]; ring
private theorem fl2 (u : ℕ → S) : (fw u).1.1.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 0) P2 N2]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P2, N2, List.sum_cons]; ring
private theorem fl3 (u : ℕ → S) : (fw u).1.1.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 0) P3 N3]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P3, N3, List.sum_cons]; ring
private theorem fl4 (u : ℕ → S) : (fw u).1.1.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 0) P4 N4]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P4, N4, List.sum_cons]; ring
private theorem fl5 (u : ℕ → S) : (fw u).1.1.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 0) P5 N5]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P5, N5, List.sum_cons]; ring
private theorem fl6 (u : ℕ → S) : (fw u).1.1.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 0) P6 N6]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P6, N6, List.sum_cons]; ring
private theorem fl7 (u : ℕ → S) : (fw u).1.1.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 0) P7 N7]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P7, N7, List.sum_cons]; ring
private theorem fl8 (u : ℕ → S) : (fw u).1.1.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 0) P8 N8]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P8, N8, List.sum_cons]; ring
private theorem fl9 (u : ℕ → S) : (fw u).1.1.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 0 0) P9 N9]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P9, N9, List.sum_cons]; ring
private theorem fl10 (u : ℕ → S) : (fw u).1.1.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 0 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 0 0) P10 N10]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P10, N10, List.sum_cons]; ring
private theorem fl11 (u : ℕ → S) : (fw u).1.2.1 = ∑ c ∈ range 44, (sgn 0 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 0) P11 N11]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P11, N11, List.sum_cons]; ring
private theorem fl12 (u : ℕ → S) : (fw u).1.2.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 0) P12 N12]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P12, N12, List.sum_cons]; ring
private theorem fl13 (u : ℕ → S) : (fw u).1.2.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 0) P13 N13]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P13, N13, List.sum_cons]; ring
private theorem fl14 (u : ℕ → S) : (fw u).1.2.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 0) P14 N14]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P14, N14, List.sum_cons]; ring
private theorem fl15 (u : ℕ → S) : (fw u).1.2.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 0) P15 N15]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P15, N15, List.sum_cons]; ring
private theorem fl16 (u : ℕ → S) : (fw u).1.2.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 0) P16 N16]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P16, N16, List.sum_cons]; ring
private theorem fl17 (u : ℕ → S) : (fw u).1.2.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 0) P17 N17]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P17, N17, List.sum_cons]; ring
private theorem fl18 (u : ℕ → S) : (fw u).1.2.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 0) P18 N18]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P18, N18, List.sum_cons]; ring
private theorem fl19 (u : ℕ → S) : (fw u).1.2.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 0) P19 N19]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P19, N19, List.sum_cons]; ring
private theorem fl20 (u : ℕ → S) : (fw u).1.2.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 1 0) P20 N20]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P20, N20, List.sum_cons]; ring
private theorem fl21 (u : ℕ → S) : (fw u).1.2.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 1 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 1 0) P21 N21]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P21, N21, List.sum_cons]; ring
private theorem fl22 (u : ℕ → S) : (fw u).2.1.1 = ∑ c ∈ range 44, (sgn 0 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 0 1) P22 N22]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P22, N22, List.sum_cons]; ring
private theorem fl23 (u : ℕ → S) : (fw u).2.1.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 0 1) P23 N23]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P23, N23, List.sum_cons]; ring
private theorem fl24 (u : ℕ → S) : (fw u).2.1.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 0 1) P24 N24]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P24, N24, List.sum_cons]; ring
private theorem fl25 (u : ℕ → S) : (fw u).2.1.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 0 1) P25 N25]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P25, N25, List.sum_cons]; ring
private theorem fl26 (u : ℕ → S) : (fw u).2.1.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 0 1) P26 N26]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P26, N26, List.sum_cons]; ring
private theorem fl27 (u : ℕ → S) : (fw u).2.1.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 0 1) P27 N27]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P27, N27, List.sum_cons]; ring
private theorem fl28 (u : ℕ → S) : (fw u).2.1.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 0 1) P28 N28]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P28, N28, List.sum_cons]; ring
private theorem fl29 (u : ℕ → S) : (fw u).2.1.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 0 1) P29 N29]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P29, N29, List.sum_cons]; ring
private theorem fl30 (u : ℕ → S) : (fw u).2.1.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 0 1) P30 N30]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P30, N30, List.sum_cons]; ring
private theorem fl31 (u : ℕ → S) : (fw u).2.1.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 0 1) P31 N31]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P31, N31, List.sum_cons]; ring
private theorem fl32 (u : ℕ → S) : (fw u).2.1.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 0 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 0 1) P32 N32]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P32, N32, List.sum_cons]; ring
private theorem fl33 (u : ℕ → S) : (fw u).2.2.1 = ∑ c ∈ range 44, (sgn 0 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 0 1 1) P33 N33]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, Finset.sum_range_succ, P33, N33, List.sum_cons]; ring
private theorem fl34 (u : ℕ → S) : (fw u).2.2.2.val ⟨0, by decide⟩ = ∑ c ∈ range 44, (sgn 1 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1 1 1) P34 N34]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P34, N34, List.sum_cons]; ring
private theorem fl35 (u : ℕ → S) : (fw u).2.2.2.val ⟨1, by decide⟩ = ∑ c ∈ range 44, (sgn 2 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 2 1 1) P35 N35]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P35, N35, List.sum_cons]; ring
private theorem fl36 (u : ℕ → S) : (fw u).2.2.2.val ⟨2, by decide⟩ = ∑ c ∈ range 44, (sgn 3 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 3 1 1) P36 N36]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P36, N36, List.sum_cons]; ring
private theorem fl37 (u : ℕ → S) : (fw u).2.2.2.val ⟨3, by decide⟩ = ∑ c ∈ range 44, (sgn 4 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 4 1 1) P37 N37]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P37, N37, List.sum_cons]; ring
private theorem fl38 (u : ℕ → S) : (fw u).2.2.2.val ⟨4, by decide⟩ = ∑ c ∈ range 44, (sgn 5 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 5 1 1) P38 N38]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P38, N38, List.sum_cons]; ring
private theorem fl39 (u : ℕ → S) : (fw u).2.2.2.val ⟨5, by decide⟩ = ∑ c ∈ range 44, (sgn 6 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 6 1 1) P39 N39]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P39, N39, List.sum_cons]; ring
private theorem fl40 (u : ℕ → S) : (fw u).2.2.2.val ⟨6, by decide⟩ = ∑ c ∈ range 44, (sgn 7 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 7 1 1) P40 N40]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P40, N40, List.sum_cons]; ring
private theorem fl41 (u : ℕ → S) : (fw u).2.2.2.val ⟨7, by decide⟩ = ∑ c ∈ range 44, (sgn 8 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 8 1 1) P41 N41]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P41, N41, List.sum_cons]; ring
private theorem fl42 (u : ℕ → S) : (fw u).2.2.2.val ⟨8, by decide⟩ = ∑ c ∈ range 44, (sgn 9 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 9 1 1) P42 N42]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P42, N42, List.sum_cons]; ring
private theorem fl43 (u : ℕ → S) : (fw u).2.2.2.val ⟨9, by decide⟩ = ∑ c ∈ range 44, (sgn 10 1 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 10 1 1) P43 N43]; simp [fw, tfQ, comp, unitTf, stage2, stage11, stagePrime, P43, N43, List.sum_cons]; ring
end Fwd

private def checkAll (loTab hiTab bias86 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 44 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (invOut pLo c) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (invOut pHi c) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab


private def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
private noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk0 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB0) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB1Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P1) (sumL r N1), sb (24 * len 2) (sumL r P2) (sumL r N2), sb (24 * len 2) (sumL r P3) (sumL r N3), sb (24 * len 2) (sumL r P4) (sumL r N4), sb (24 * len 2) (sumL r P5) (sumL r N5)), (sb (24 * len 2) (sumL r P6) (sumL r N6), sb (24 * len 2) (sumL r P7) (sumL r N7), sb (24 * len 2) (sumL r P8) (sumL r N8), sb (24 * len 2) (sumL r P9) (sumL r N9), sb (24 * len 2) (sumL r P10) (sumL r N10)))
private noncomputable def initB1 : X10T ℕ := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S1 : { r : List (ℕ × ℕ) // r = cpS1 initB1 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB1 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB1) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB1) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB1) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB1) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1T23 (r : ℕ) : ℕ := if r < 5 then (b1S2_0.1.getD r (0, zeroL1)).1 else (b1S2_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b1L2 (r : ℕ) : LevelWin := if r < 5 then (b1S2_0.1.getD r (0, zeroL1)).2 else (b1S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1T35 (r : ℕ) : ℕ := if r < 5 then (b1S3_0.1.getD r (0, zeroL1)).1 else (b1S3_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b1L3 (r : ℕ) : LevelWin := if r < 5 then (b1S3_0.1.getD r (0, zeroL1)).2 else (b1S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b1T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1T47 (r : ℕ) : ℕ := if r < 5 then (b1S4_0.1.getD r (0, zeroL1)).1 else (b1S4_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b1L4 (r : ℕ) : LevelWin := if r < 5 then (b1S4_0.1.getD r (0, zeroL1)).2 else (b1S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b1T23 i)) b1T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1L5 (r : ℕ) : LevelWin := if r < 5 then b1S5_0.1.getD r zeroL1 else b1S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b1T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b1T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1L6 (r : ℕ) : LevelWin := b1S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S7 : { r : List LevelWin // r = cpS7 b1T35 b1T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b1T35 b1T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b1GetLW (r : ℕ) : LeafWin := mergeLevels (b1S1.1.getD r (0, 0)) (b1L2 r) (b1L3 r) (b1L4 r) (b1L5 r) (b1L6 r) (b1S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F0 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F1 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1F2 : { r : List (ℕ × ℕ) // r = finChunk b1GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b1GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB2Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P11) (sumL r N11)
private noncomputable def initB2 : ℕ := initB2Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk2 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB3Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P12) (sumL r N12), sb (24 * len 2) (sumL r P13) (sumL r N13), sb (24 * len 2) (sumL r P14) (sumL r N14), sb (24 * len 2) (sumL r P15) (sumL r N15), sb (24 * len 2) (sumL r P16) (sumL r N16)), (sb (24 * len 2) (sumL r P17) (sumL r N17), sb (24 * len 2) (sumL r P18) (sumL r N18), sb (24 * len 2) (sumL r P19) (sumL r N19), sb (24 * len 2) (sumL r P20) (sumL r N20), sb (24 * len 2) (sumL r P21) (sumL r N21)))
private noncomputable def initB3 : X10T ℕ := initB3Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S1 : { r : List (ℕ × ℕ) // r = cpS1 initB3 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB3 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB3) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB3) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB3) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB3) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3T23 (r : ℕ) : ℕ := if r < 5 then (b3S2_0.1.getD r (0, zeroL1)).1 else (b3S2_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b3L2 (r : ℕ) : LevelWin := if r < 5 then (b3S2_0.1.getD r (0, zeroL1)).2 else (b3S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3T35 (r : ℕ) : ℕ := if r < 5 then (b3S3_0.1.getD r (0, zeroL1)).1 else (b3S3_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b3L3 (r : ℕ) : LevelWin := if r < 5 then (b3S3_0.1.getD r (0, zeroL1)).2 else (b3S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b3T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3T47 (r : ℕ) : ℕ := if r < 5 then (b3S4_0.1.getD r (0, zeroL1)).1 else (b3S4_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b3L4 (r : ℕ) : LevelWin := if r < 5 then (b3S4_0.1.getD r (0, zeroL1)).2 else (b3S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b3T23 i)) b3T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3L5 (r : ℕ) : LevelWin := if r < 5 then b3S5_0.1.getD r zeroL1 else b3S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b3T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b3T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3L6 (r : ℕ) : LevelWin := b3S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3S7 : { r : List LevelWin // r = cpS7 b3T35 b3T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b3T35 b3T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b3GetLW (r : ℕ) : LeafWin := mergeLevels (b3S1.1.getD r (0, 0)) (b3L2 r) (b3L3 r) (b3L4 r) (b3L5 r) (b3L6 r) (b3S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F0 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F1 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b3F2 : { r : List (ℕ × ℕ) // r = finChunk b3GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b3GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB4Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P22) (sumL r N22)
private noncomputable def initB4 : ℕ := initB4Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk4 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB4) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB5Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P23) (sumL r N23), sb (24 * len 2) (sumL r P24) (sumL r N24), sb (24 * len 2) (sumL r P25) (sumL r N25), sb (24 * len 2) (sumL r P26) (sumL r N26), sb (24 * len 2) (sumL r P27) (sumL r N27)), (sb (24 * len 2) (sumL r P28) (sumL r N28), sb (24 * len 2) (sumL r P29) (sumL r N29), sb (24 * len 2) (sumL r P30) (sumL r N30), sb (24 * len 2) (sumL r P31) (sumL r N31), sb (24 * len 2) (sumL r P32) (sumL r N32)))
private noncomputable def initB5 : X10T ℕ := initB5Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S1 : { r : List (ℕ × ℕ) // r = cpS1 initB5 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB5) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB5) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB5) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB5) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5T23 (r : ℕ) : ℕ := if r < 5 then (b5S2_0.1.getD r (0, zeroL1)).1 else (b5S2_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b5L2 (r : ℕ) : LevelWin := if r < 5 then (b5S2_0.1.getD r (0, zeroL1)).2 else (b5S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5T35 (r : ℕ) : ℕ := if r < 5 then (b5S3_0.1.getD r (0, zeroL1)).1 else (b5S3_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b5L3 (r : ℕ) : LevelWin := if r < 5 then (b5S3_0.1.getD r (0, zeroL1)).2 else (b5S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b5T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5T47 (r : ℕ) : ℕ := if r < 5 then (b5S4_0.1.getD r (0, zeroL1)).1 else (b5S4_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b5L4 (r : ℕ) : LevelWin := if r < 5 then (b5S4_0.1.getD r (0, zeroL1)).2 else (b5S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b5T23 i)) b5T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5L5 (r : ℕ) : LevelWin := if r < 5 then b5S5_0.1.getD r zeroL1 else b5S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b5T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b5T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5L6 (r : ℕ) : LevelWin := b5S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5S7 : { r : List LevelWin // r = cpS7 b5T35 b5T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b5T35 b5T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b5GetLW (r : ℕ) : LeafWin := mergeLevels (b5S1.1.getD r (0, 0)) (b5L2 r) (b5L3 r) (b5L4 r) (b5L5 r) (b5L6 r) (b5S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F0 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F1 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b5F2 : { r : List (ℕ × ℕ) // r = finChunk b5GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b5GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private def initB6Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P33) (sumL r N33)
private noncomputable def initB6 : ℕ := initB6Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def blk6 : { r : ℕ // r = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) } := by refine ⟨?v, haveI _x : ?v = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 initB6) := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB7Fn (r : ℕ → ℕ) : X10T ℕ := ((sb (24 * len 2) (sumL r P34) (sumL r N34), sb (24 * len 2) (sumL r P35) (sumL r N35), sb (24 * len 2) (sumL r P36) (sumL r N36), sb (24 * len 2) (sumL r P37) (sumL r N37), sb (24 * len 2) (sumL r P38) (sumL r N38)), (sb (24 * len 2) (sumL r P39) (sumL r N39), sb (24 * len 2) (sumL r P40) (sumL r N40), sb (24 * len 2) (sumL r P41) (sumL r N41), sb (24 * len 2) (sumL r P42) (sumL r N42), sb (24 * len 2) (sumL r P43) (sumL r N43)))
private noncomputable def initB7 : X10T ℕ := initB7Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S1 : { r : List (ℕ × ℕ) // r = cpS1 initB7 } := by refine ⟨?v, haveI _x : ?v = cpS1 initB7 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S2_0 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB7) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB7) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S2_1 : { r : List (ℕ × LevelWin) // r = cpSqT 2 3 (get10 initB7) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 2 3 (get10 initB7) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7T23 (r : ℕ) : ℕ := if r < 5 then (b7S2_0.1.getD r (0, zeroL1)).1 else (b7S2_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b7L2 (r : ℕ) : LevelWin := if r < 5 then (b7S2_0.1.getD r (0, zeroL1)).2 else (b7S2_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S3_0 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S3_1 : { r : List (ℕ × LevelWin) // r = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlT 3 5 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7T35 (r : ℕ) : ℕ := if r < 5 then (b7S3_0.1.getD r (0, zeroL1)).1 else (b7S3_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b7L3 (r : ℕ) : LevelWin := if r < 5 then (b7S3_0.1.getD r (0, zeroL1)).2 else (b7S3_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S4_0 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 0 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S4_1 : { r : List (ℕ × LevelWin) // r = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 5 5 } := by refine ⟨?v, haveI _x : ?v = cpSqT 4 7 (fun i => md (lenBits 4) (b7T23 i)) 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7T47 (r : ℕ) : ℕ := if r < 5 then (b7S4_0.1.getD r (0, zeroL1)).1 else (b7S4_1.1.getD (r - 5) (0, zeroL1)).1
private noncomputable def b7L4 (r : ℕ) : LevelWin := if r < 5 then (b7S4_0.1.getD r (0, zeroL1)).2 else (b7S4_1.1.getD (r - 5) (0, zeroL1)).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S5_0 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 0 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 0 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S5_1 : { r : List LevelWin // r = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 5 5 } := by refine ⟨?v, haveI _x : ?v = cpMlL 5 (fun i => md (lenBits 5) (b7T23 i)) b7T35 5 5 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7L5 (r : ℕ) : LevelWin := if r < 5 then b7S5_0.1.getD r zeroL1 else b7S5_1.1.getD (r - 5) zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S6_0 : { r : List LevelWin // r = cpSqL 6 (fun i => md (lenBits 6) (b7T35 i)) 0 10 } := by refine ⟨?v, haveI _x : ?v = cpSqL 6 (fun i => md (lenBits 6) (b7T35 i)) 0 10 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7L6 (r : ℕ) : LevelWin := b7S6_0.1.getD r zeroL1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7S7 : { r : List LevelWin // r = cpS7 b7T35 b7T47 } := by refine ⟨?v, haveI _x : ?v = cpS7 b7T35 b7T47 := (by conv => rhs; reduce); ?_⟩; decide +kernel
private noncomputable def b7GetLW (r : ℕ) : LeafWin := mergeLevels (b7S1.1.getD r (0, 0)) (b7L2 r) (b7L3 r) (b7L4 r) (b7L5 r) (b7L6 r) (b7S7.1.getD r zeroL1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F0 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 0 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 0 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F1 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 4 4 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 4 4 := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b7F2 : { r : List (ℕ × ℕ) // r = finChunk b7GetLW 8 2 } := by refine ⟨?v, haveI _x : ?v = finChunk b7GetLW 8 2 := (by conv => rhs; reduce); ?_⟩; decide +kernel

private noncomputable def verifyQ : Bool :=
  bindZ (buildLinTabS loLineW_q92 lastLoV_q92) fun loTab =>
  bindZ (buildLinTabS hiLineW_q92 lastHiV_q92) fun hiTab =>
  bindZ (ones 96 nodes * 2 ^ 86) fun bias86 =>
  checkAll loTab hiTab bias86 ⟨(blkL blk0.1 0), (g1 b1F0.1 0), (g1 b1F0.1 1), (g1 b1F0.1 2), (g1 b1F0.1 3), (g1 b1F1.1 0), (g1 b1F1.1 1), (g1 b1F1.1 2), (g1 b1F1.1 3), (g1 b1F2.1 0), (g1 b1F2.1 1), (blkL blk2.1 0), (g1 b3F0.1 0), (g1 b3F0.1 1), (g1 b3F0.1 2), (g1 b3F0.1 3), (g1 b3F1.1 0), (g1 b3F1.1 1), (g1 b3F1.1 2), (g1 b3F1.1 3), (g1 b3F2.1 0), (g1 b3F2.1 1), (blkL blk4.1 0), (g1 b5F0.1 0), (g1 b5F0.1 1), (g1 b5F0.1 2), (g1 b5F0.1 3), (g1 b5F1.1 0), (g1 b5F1.1 1), (g1 b5F1.1 2), (g1 b5F1.1 3), (g1 b5F2.1 0), (g1 b5F2.1 1), (blkL blk6.1 0), (g1 b7F0.1 0), (g1 b7F0.1 1), (g1 b7F0.1 2), (g1 b7F0.1 3), (g1 b7F1.1 0), (g1 b7F1.1 1), (g1 b7F1.1 2), (g1 b7F1.1 3), (g1 b7F2.1 0), (g1 b7F2.1 1)⟩ ⟨(blkH blk0.1 0), (g2 b1F0.1 0), (g2 b1F0.1 1), (g2 b1F0.1 2), (g2 b1F0.1 3), (g2 b1F1.1 0), (g2 b1F1.1 1), (g2 b1F1.1 2), (g2 b1F1.1 3), (g2 b1F2.1 0), (g2 b1F2.1 1), (blkH blk2.1 0), (g2 b3F0.1 0), (g2 b3F0.1 1), (g2 b3F0.1 2), (g2 b3F0.1 3), (g2 b3F1.1 0), (g2 b3F1.1 1), (g2 b3F1.1 2), (g2 b3F1.1 3), (g2 b3F2.1 0), (g2 b3F2.1 1), (blkH blk4.1 0), (g2 b5F0.1 0), (g2 b5F0.1 1), (g2 b5F0.1 2), (g2 b5F0.1 3), (g2 b5F1.1 0), (g2 b5F1.1 1), (g2 b5F1.1 2), (g2 b5F1.1 3), (g2 b5F2.1 0), (g2 b5F2.1 1), (blkH blk6.1 0), (g2 b7F0.1 0), (g2 b7F0.1 1), (g2 b7F0.1 2), (g2 b7F0.1 3), (g2 b7F1.1 0), (g2 b7F1.1 1), (g2 b7F1.1 2), (g2 b7F1.1 3), (g2 b7F2.1 0), (g2 b7F2.1 1)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyQ_ok : verifyQ = true := by decide +kernel

private def G : GroupSpec 92 :=
  mkGroupSpec 44 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem res_lt_all : ∀ c < 44, res c < 92 := G.res_lt
private theorem dl_spec_all : ∀ r < 92, r.Coprime 92 → dl r < 44 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 a1 a2 : ℕ) (h0 : a0 < 11 := by decide) (h1 : a1 < 2 := by decide) (h2 : a2 < 2 := by decide) : ∀ c < G.size, |sgn a0 a1 a2 c| ≤ 1 := fun c hc => sgn_abs a0 a1 a2 c h0 h1 h2 hc

set_option maxRecDepth 65536 in
private theorem rowExp_eq (c : ℕ) (hc : c < 44) :
    rowExp c = packed 24 n1 (fun i => count 92 B0 logBin 1 (res c) (origin + i)) := by
  rw [rowExp_eq_raw c hc]
  have h1 : allRange 6 44 0 (fun j => decide (slotIdx.getD j 0 < unitSlotsA.length ∧ unitSlotsA.getD (slotIdx.getD j 0) 0 = 164 + res j)) = true := by decide
  have hm := (allRange_eq 6 44 0 _ (by decide)).mp h1 c hc
  rw [Nat.zero_add, decide_eq_true_eq] at hm
  exact expRowA_eq_packed (slotIdx.getD c 0) 92 164 (res c) hm.1 hm.2 (res_lt_all c hc) (fun s sz => slotVal_q92 s sz _ (res_lt_all c hc))

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 44) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 92 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 44, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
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
    tPair G M96 (sgn 1 0 0) (g1 b1F0.1 0) (g2 b1F0.1 0) ∧ tPair G M96 (sgn 2 0 0) (g1 b1F0.1 1) (g2 b1F0.1 1) ∧ tPair G M96 (sgn 3 0 0) (g1 b1F0.1 2) (g2 b1F0.1 2) ∧ tPair G M96 (sgn 4 0 0) (g1 b1F0.1 3) (g2 b1F0.1 3) ∧ tPair G M96 (sgn 5 0 0) (g1 b1F1.1 0) (g2 b1F1.1 0) ∧ tPair G M96 (sgn 6 0 0) (g1 b1F1.1 1) (g2 b1F1.1 1) ∧ tPair G M96 (sgn 7 0 0) (g1 b1F1.1 2) (g2 b1F1.1 2) ∧ tPair G M96 (sgn 8 0 0) (g1 b1F1.1 3) (g2 b1F1.1 3) ∧ tPair G M96 (sgn 9 0 0) (g1 b1F2.1 0) (g2 b1F2.1 0) ∧ tPair G M96 (sgn 10 0 0) (g1 b1F2.1 1) (g2 b1F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB1 = ((tfQ (ZMod M)).fwd (R1 M)).1.1.2 := by
    intro M hM
    dsimp only [initB1, initB1Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 0) P1 N1 _ (fl1 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 0) P2 N2 _ (fl2 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 0 0) P3 N3 _ (fl3 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 0 0) P4 N4 _ (fl4 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 0 0) P5 N5 _ (fl5 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 0 0) P6 N6 _ (fl6 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 0 0) P7 N7 _ (fl7 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 0 0) P8 N8 _ (fl8 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 0 0) P9 N9 _ (fl9 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 0 0) P10 N10 _ (fl10 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB1 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 0 0) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 0 0) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 0 0) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 0 0) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 0 0) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 0 0) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 0 0) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 0 0) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 0 0) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 0 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl1 _, fl2 _, fl3 _, fl4 _, fl5 _, fl6 _, fl7 _, fl8 _, fl9 _, fl10 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b1T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB1) (md (lenBits 2) (polySqNat 10 (get10 initB1) 10)) r) ∧ b1L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB1) (md (lenBits 2) (polySqNat 10 (get10 initB1) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1T23, b1L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b1S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1T23, b1L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b1S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b1T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 10)) r) ∧ b1L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB1 i)) b1T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1T35, b1L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b1S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1T35, b1L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b1S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b1T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b1T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b1T23 i)) 10)) r) ∧ b1L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b1T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b1T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1T47, b1L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b1S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1T47, b1L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b1S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b1L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b1T23 i)) b1T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b1T23 i)) b1T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b1L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b1S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b1L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b1S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b1L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b1T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b1T35 i)) 10)) r) := fun r hr => by
    dsimp only [b1L6]; have hg := cpSqL_getD b1S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB1 b1S1.1 b1S7.1 b1T23 b1T35 b1T47 b1L2 b1L3 b1L4 b1L5 b1L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b1S1.2 h2 h3 h4 h5 h6 b1S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB1 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB1 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB1 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB1 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB1 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB1 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB1 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b1GetLW i)) (hhi : hi = finHi (b1GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 0 0) (SA 1 0 0) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b1F0.2) (fHi 0 b1F0.2),
    mkC 1 (by decide) (sgn 2 0 0) (SA 2 0 0) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b1F0.2) (fHi 1 b1F0.2),
    mkC 2 (by decide) (sgn 3 0 0) (SA 3 0 0) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b1F0.2) (fHi 2 b1F0.2),
    mkC 3 (by decide) (sgn 4 0 0) (SA 4 0 0) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b1F0.2) (fHi 3 b1F0.2),
    mkC 4 (by decide) (sgn 5 0 0) (SA 5 0 0) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b1F1.2) (fHi 0 b1F1.2),
    mkC 5 (by decide) (sgn 6 0 0) (SA 6 0 0) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b1F1.2) (fHi 1 b1F1.2),
    mkC 6 (by decide) (sgn 7 0 0) (SA 7 0 0) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b1F1.2) (fHi 2 b1F1.2),
    mkC 7 (by decide) (sgn 8 0 0) (SA 8 0 0) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b1F1.2) (fHi 3 b1F1.2),
    mkC 8 (by decide) (sgn 9 0 0) (SA 9 0 0) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b1F2.2) (fHi 0 b1F2.2),
    mkC 9 (by decide) (sgn 10 0 0) (SA 10 0 0) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b1F2.2) (fHi 1 b1F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block2_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 0) (blkL blk2.1 0) (blkH blk2.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB2 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1.2.1 := by
    intro M hM
    dsimp only [initB2, initB2Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 0) P11 N11 _ (fl11 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 0) (SA 0 1 0) initB2 blk2.1 blk2.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl11 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block3_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 0) (g1 b3F0.1 0) (g2 b3F0.1 0) ∧ tPair G M96 (sgn 2 1 0) (g1 b3F0.1 1) (g2 b3F0.1 1) ∧ tPair G M96 (sgn 3 1 0) (g1 b3F0.1 2) (g2 b3F0.1 2) ∧ tPair G M96 (sgn 4 1 0) (g1 b3F0.1 3) (g2 b3F0.1 3) ∧ tPair G M96 (sgn 5 1 0) (g1 b3F1.1 0) (g2 b3F1.1 0) ∧ tPair G M96 (sgn 6 1 0) (g1 b3F1.1 1) (g2 b3F1.1 1) ∧ tPair G M96 (sgn 7 1 0) (g1 b3F1.1 2) (g2 b3F1.1 2) ∧ tPair G M96 (sgn 8 1 0) (g1 b3F1.1 3) (g2 b3F1.1 3) ∧ tPair G M96 (sgn 9 1 0) (g1 b3F2.1 0) (g2 b3F2.1 0) ∧ tPair G M96 (sgn 10 1 0) (g1 b3F2.1 1) (g2 b3F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB3 = ((tfQ (ZMod M)).fwd (R1 M)).1.2.2 := by
    intro M hM
    dsimp only [initB3, initB3Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 0) P12 N12 _ (fl12 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 0) P13 N13 _ (fl13 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 1 0) P14 N14 _ (fl14 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 1 0) P15 N15 _ (fl15 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 1 0) P16 N16 _ (fl16 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 1 0) P17 N17 _ (fl17 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 1 0) P18 N18 _ (fl18 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 1 0) P19 N19 _ (fl19 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 1 0) P20 N20 _ (fl20 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 1 0) P21 N21 _ (fl21 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB3 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 1 0) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 1 0) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 1 0) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 1 0) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 1 0) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 1 0) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 1 0) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 1 0) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 1 0) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 1 0) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).1.2.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl12 _, fl13 _, fl14 _, fl15 _, fl16 _, fl17 _, fl18 _, fl19 _, fl20 _, fl21 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b3T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB3) (md (lenBits 2) (polySqNat 10 (get10 initB3) 10)) r) ∧ b3L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB3) (md (lenBits 2) (polySqNat 10 (get10 initB3) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3T23, b3L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b3S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3T23, b3L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b3S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b3T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 10)) r) ∧ b3L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB3 i)) b3T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3T35, b3L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b3S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3T35, b3L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b3S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b3T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b3T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b3T23 i)) 10)) r) ∧ b3L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b3T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b3T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3T47, b3L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b3S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3T47, b3L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b3S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b3L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b3T23 i)) b3T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b3T23 i)) b3T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b3L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b3S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b3L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b3S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b3L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b3T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b3T35 i)) 10)) r) := fun r hr => by
    dsimp only [b3L6]; have hg := cpSqL_getD b3S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB3 b3S1.1 b3S7.1 b3T23 b3T35 b3T47 b3L2 b3L3 b3L4 b3L5 b3L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b3S1.2 h2 h3 h4 h5 h6 b3S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB3 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB3 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB3 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB3 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB3 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB3 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB3 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b3GetLW i)) (hhi : hi = finHi (b3GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 1 0) (SA 1 1 0) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b3F0.2) (fHi 0 b3F0.2),
    mkC 1 (by decide) (sgn 2 1 0) (SA 2 1 0) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b3F0.2) (fHi 1 b3F0.2),
    mkC 2 (by decide) (sgn 3 1 0) (SA 3 1 0) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b3F0.2) (fHi 2 b3F0.2),
    mkC 3 (by decide) (sgn 4 1 0) (SA 4 1 0) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b3F0.2) (fHi 3 b3F0.2),
    mkC 4 (by decide) (sgn 5 1 0) (SA 5 1 0) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b3F1.2) (fHi 0 b3F1.2),
    mkC 5 (by decide) (sgn 6 1 0) (SA 6 1 0) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b3F1.2) (fHi 1 b3F1.2),
    mkC 6 (by decide) (sgn 7 1 0) (SA 7 1 0) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b3F1.2) (fHi 2 b3F1.2),
    mkC 7 (by decide) (sgn 8 1 0) (SA 8 1 0) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b3F1.2) (fHi 3 b3F1.2),
    mkC 8 (by decide) (sgn 9 1 0) (SA 9 1 0) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b3F2.2) (fHi 0 b3F2.2),
    mkC 9 (by decide) (sgn 10 1 0) (SA 10 1 0) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b3F2.2) (fHi 1 b3F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block4_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 0 1) (blkL blk4.1 0) (blkH blk4.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB4 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.1.1 := by
    intro M hM
    dsimp only [initB4, initB4Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 0 1) P22 N22 _ (fl22 _)
    exact c0
  exact sound_S G hM96 (sgn 0 0 1) (SA 0 0 1) initB4 blk4.1 blk4.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl22 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block5_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 0 1) (g1 b5F0.1 0) (g2 b5F0.1 0) ∧ tPair G M96 (sgn 2 0 1) (g1 b5F0.1 1) (g2 b5F0.1 1) ∧ tPair G M96 (sgn 3 0 1) (g1 b5F0.1 2) (g2 b5F0.1 2) ∧ tPair G M96 (sgn 4 0 1) (g1 b5F0.1 3) (g2 b5F0.1 3) ∧ tPair G M96 (sgn 5 0 1) (g1 b5F1.1 0) (g2 b5F1.1 0) ∧ tPair G M96 (sgn 6 0 1) (g1 b5F1.1 1) (g2 b5F1.1 1) ∧ tPair G M96 (sgn 7 0 1) (g1 b5F1.1 2) (g2 b5F1.1 2) ∧ tPair G M96 (sgn 8 0 1) (g1 b5F1.1 3) (g2 b5F1.1 3) ∧ tPair G M96 (sgn 9 0 1) (g1 b5F2.1 0) (g2 b5F2.1 0) ∧ tPair G M96 (sgn 10 0 1) (g1 b5F2.1 1) (g2 b5F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB5 = ((tfQ (ZMod M)).fwd (R1 M)).2.1.2 := by
    intro M hM
    dsimp only [initB5, initB5Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 0 1) P23 N23 _ (fl23 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 0 1) P24 N24 _ (fl24 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 0 1) P25 N25 _ (fl25 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 0 1) P26 N26 _ (fl26 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 0 1) P27 N27 _ (fl27 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 0 1) P28 N28 _ (fl28 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 0 1) P29 N29 _ (fl29 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 0 1) P30 N30 _ (fl30 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 0 1) P31 N31 _ (fl31 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 0 1) P32 N32 _ (fl32 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB5 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 0 1) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 0 1) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 0 1) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 0 1) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 0 1) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 0 1) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 0 1) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 0 1) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 0 1) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 0 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.1.2) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl23 _, fl24 _, fl25 _, fl26 _, fl27 _, fl28 _, fl29 _, fl30 _, fl31 _, fl32 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b5T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB5) (md (lenBits 2) (polySqNat 10 (get10 initB5) 10)) r) ∧ b5L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB5) (md (lenBits 2) (polySqNat 10 (get10 initB5) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5T23, b5L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b5S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5T23, b5L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b5S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b5T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 10)) r) ∧ b5L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB5 i)) b5T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5T35, b5L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b5S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5T35, b5L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b5S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b5T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b5T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b5T23 i)) 10)) r) ∧ b5L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b5T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b5T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5T47, b5L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b5S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5T47, b5L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b5S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b5L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b5T23 i)) b5T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b5T23 i)) b5T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b5L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b5S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b5L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b5S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b5L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b5T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b5T35 i)) 10)) r) := fun r hr => by
    dsimp only [b5L6]; have hg := cpSqL_getD b5S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB5 b5S1.1 b5S7.1 b5T23 b5T35 b5T47 b5L2 b5L3 b5L4 b5L5 b5L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b5S1.2 h2 h3 h4 h5 h6 b5S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB5 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB5 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB5 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB5 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB5 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB5 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB5 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b5GetLW i)) (hhi : hi = finHi (b5GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 0 1) (SA 1 0 1) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b5F0.2) (fHi 0 b5F0.2),
    mkC 1 (by decide) (sgn 2 0 1) (SA 2 0 1) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b5F0.2) (fHi 1 b5F0.2),
    mkC 2 (by decide) (sgn 3 0 1) (SA 3 0 1) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b5F0.2) (fHi 2 b5F0.2),
    mkC 3 (by decide) (sgn 4 0 1) (SA 4 0 1) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b5F0.2) (fHi 3 b5F0.2),
    mkC 4 (by decide) (sgn 5 0 1) (SA 5 0 1) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b5F1.2) (fHi 0 b5F1.2),
    mkC 5 (by decide) (sgn 6 0 1) (SA 6 0 1) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b5F1.2) (fHi 1 b5F1.2),
    mkC 6 (by decide) (sgn 7 0 1) (SA 7 0 1) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b5F1.2) (fHi 2 b5F1.2),
    mkC 7 (by decide) (sgn 8 0 1) (SA 8 0 1) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b5F1.2) (fHi 3 b5F1.2),
    mkC 8 (by decide) (sgn 9 0 1) (SA 9 0 1) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b5F2.2) (fHi 0 b5F2.2),
    mkC 9 (by decide) (sgn 10 0 1) (SA 10 0 1) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b5F2.2) (fHi 1 b5F2.2)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block6_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 0 1 1) (blkL blk6.1 0) (blkH blk6.1 0) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB6 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2.2.1 := by
    intro M hM
    dsimp only [initB6, initB6Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 0 1 1) P33 N33 _ (fl33 _)
    exact c0
  exact sound_S G hM96 (sgn 0 1 1) (SA 0 1 1) initB6 blk6.1 blk6.2 fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.1) (tf_k M k hk1)
    simp only [prod_fst_pow, prod_snd_pow] at htf
    rw [hz, ← htf]
    exact fl33 _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block7_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nodes)) :
    tPair G M96 (sgn 1 1 1) (g1 b7F0.1 0) (g2 b7F0.1 0) ∧ tPair G M96 (sgn 2 1 1) (g1 b7F0.1 1) (g2 b7F0.1 1) ∧ tPair G M96 (sgn 3 1 1) (g1 b7F0.1 2) (g2 b7F0.1 2) ∧ tPair G M96 (sgn 4 1 1) (g1 b7F0.1 3) (g2 b7F0.1 3) ∧ tPair G M96 (sgn 5 1 1) (g1 b7F1.1 0) (g2 b7F1.1 0) ∧ tPair G M96 (sgn 6 1 1) (g1 b7F1.1 1) (g2 b7F1.1 1) ∧ tPair G M96 (sgn 7 1 1) (g1 b7F1.1 2) (g2 b7F1.1 2) ∧ tPair G M96 (sgn 8 1 1) (g1 b7F1.1 3) (g2 b7F1.1 3) ∧ tPair G M96 (sgn 9 1 1) (g1 b7F2.1 0) (g2 b7F2.1 0) ∧ tPair G M96 (sgn 10 1 1) (g1 b7F2.1 1) (g2 b7F2.1 1) := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → cast11 (fun x : ℕ => (x : ZMod M)) initB7 = ((tfQ (ZMod M)).fwd (R1 M)).2.2.2 := by
    intro M hM
    dsimp only [initB7, initB7Fn]
    have c0 := sb_sumL_eq hM (hre_M M) (sgn 1 1 1) P34 N34 _ (fl34 _)
    have c1 := sb_sumL_eq hM (hre_M M) (sgn 2 1 1) P35 N35 _ (fl35 _)
    have c2 := sb_sumL_eq hM (hre_M M) (sgn 3 1 1) P36 N36 _ (fl36 _)
    have c3 := sb_sumL_eq hM (hre_M M) (sgn 4 1 1) P37 N37 _ (fl37 _)
    have c4 := sb_sumL_eq hM (hre_M M) (sgn 5 1 1) P38 N38 _ (fl38 _)
    have c5 := sb_sumL_eq hM (hre_M M) (sgn 6 1 1) P39 N39 _ (fl39 _)
    have c6 := sb_sumL_eq hM (hre_M M) (sgn 7 1 1) P40 N40 _ (fl40 _)
    have c7 := sb_sumL_eq hM (hre_M M) (sgn 8 1 1) P41 N41 _ (fl41 _)
    have c8 := sb_sumL_eq hM (hre_M M) (sgn 9 1 1) P42 N42 _ (fl42 _)
    have c9 := sb_sumL_eq hM (hre_M M) (sgn 10 1 1) P43 N43 _ (fl43 _)
    exact CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => c0 | 1, _ => c1 | 2, _ => c2 | 3, _ => c3 | 4, _ => c4 | 5, _ => c5 | 6, _ => c6 | 7, _ => c7 | 8, _ => c8 | 9, _ => c9 | _ + 10, h => absurd h (by omega)
  have hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Cyc11 (ZMod M)), z = cast11 (fun x : ℕ => (x : ZMod M)) initB7 ^ k → z.val ⟨0, by decide⟩ = sumK G k M (sgn 1 1 1) ∧ z.val ⟨1, by decide⟩ = sumK G k M (sgn 2 1 1) ∧ z.val ⟨2, by decide⟩ = sumK G k M (sgn 3 1 1) ∧ z.val ⟨3, by decide⟩ = sumK G k M (sgn 4 1 1) ∧ z.val ⟨4, by decide⟩ = sumK G k M (sgn 5 1 1) ∧ z.val ⟨5, by decide⟩ = sumK G k M (sgn 6 1 1) ∧ z.val ⟨6, by decide⟩ = sumK G k M (sgn 7 1 1) ∧ z.val ⟨7, by decide⟩ = sumK G k M (sgn 8 1 1) ∧ z.val ⟨8, by decide⟩ = sumK G k M (sgn 9 1 1) ∧ z.val ⟨9, by decide⟩ = sumK G k M (sgn 10 1 1) := fun k M hk1 _hk7 hMk z hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    rw [hinit M hM] at hz
    have htf := congrArg (fun w => (w).2.2.2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [hz, ← htf]
    exact ⟨fl34 _, fl35 _, fl36 _, fl37 _, fl38 _, fl39 _, fl40 _, fl41 _, fl42 _, fl43 _⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = 2 ^ lenBits 1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M, M = 2 ^ lenBits 2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M, M = 2 ^ lenBits 3 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M, M = 2 ^ lenBits 4 := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = 2 ^ lenBits 5 := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M, M = 2 ^ lenBits 6 := ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M, M = 2 ^ lenBits 7 := ⟨_, rfl⟩
  have h2 : ∀ r < 10, b7T23 r = md (lenBits 3) (cycPSqCoord (lenBits 2) 10 (get10 initB7) (md (lenBits 2) (polySqNat 10 (get10 initB7) 10)) r) ∧ b7L2 r = exK mW_ext mR_ext (bV 2) 2 (cycPSqCoord (lenBits 2) 10 (get10 initB7) (md (lenBits 2) (polySqNat 10 (get10 initB7) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7T23, b7L2]; simp only [hc0, ite_true]; have hg := cpSqT_getD b7S2_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7T23, b7L2]; simp only [hc0, ite_false]; have hg := cpSqT_getD b7S2_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h3 : ∀ r < 10, b7T35 r = md (lenBits 5) (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 10)) r) ∧ b7L3 r = exK mW_ext mR_ext (bV 3) 3 (cycPMulCoord (lenBits 3) 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 (md (lenBits 3) (polyMulNat 10 (fun i => md (lenBits 3) (get10 initB7 i)) b7T23 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7T35, b7L3]; simp only [hc0, ite_true]; have hg := cpMlT_getD b7S3_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7T35, b7L3]; simp only [hc0, ite_false]; have hg := cpMlT_getD b7S3_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h4 : ∀ r < 10, b7T47 r = md (lenBits 7) (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b7T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b7T23 i)) 10)) r) ∧ b7L4 r = exK mW_ext mR_ext (bV 4) 4 (cycPSqCoord (lenBits 4) 10 (fun i => md (lenBits 4) (b7T23 i)) (md (lenBits 4) (polySqNat 10 (fun i => md (lenBits 4) (b7T23 i)) 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7T47, b7L4]; simp only [hc0, ite_true]; have hg := cpSqT_getD b7S4_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7T47, b7L4]; simp only [hc0, ite_false]; have hg := cpSqT_getD b7S4_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h5 : ∀ r < 10, b7L5 r = exK mW_ext mR_ext (bV 5) 5 (cycPMulCoord (lenBits 5) 10 (fun i => md (lenBits 5) (b7T23 i)) b7T35 (md (lenBits 5) (polyMulNat 10 (fun i => md (lenBits 5) (b7T23 i)) b7T35 10)) r) := fun r hr => by
    by_cases hc0 : r < 5
    · dsimp only [b7L5]; simp only [hc0, ite_true]; have hg := cpMlL_getD b7S5_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
    dsimp only [b7L5]; simp only [hc0, ite_false]; have hg := cpMlL_getD b7S5_1.2 (j := (r - 5)) (by omega); rwa [show 5 + (r - 5) = r by omega] at hg
  have h6 : ∀ r < 10, b7L6 r = exK mW_ext mR_ext (bV 6) 6 (cycPSqCoord (lenBits 6) 10 (fun i => md (lenBits 6) (b7T35 i)) (md (lenBits 6) (polySqNat 10 (fun i => md (lenBits 6) (b7T35 i)) 10)) r) := fun r hr => by
    dsimp only [b7L6]; have hg := cpSqL_getD b7S6_0.2 (j := r) (by omega); rwa [show 0 + r = r by omega] at hg
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hlw⟩ := cp_chain_ex initB7 b7S1.1 b7S7.1 b7T23 b7T35 b7T47 b7L2 b7L3 b7L4 b7L5 b7L6 hM1 hM2 hM3 hM4 hM5 hM6 hM7 b7S1.2 h2 h3 h4 h5 h6 b7S7.2
  obtain ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩ := hx 1 M1 (by decide) (by decide) hM1 _ rfl
  obtain ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩ := hx 2 M2 (by decide) (by decide) hM2 _ rfl
  obtain ⟨k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9⟩ := hx 3 M3 (by decide) (by decide) hM3 _ rfl
  obtain ⟨k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9⟩ := hx 4 M4 (by decide) (by decide) hM4 _ rfl
  obtain ⟨k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9⟩ := hx 5 M5 (by decide) (by decide) hM5 _ rfl
  obtain ⟨k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9⟩ := hx 6 M6 (by decide) (by decide) hM6 _ rfl
  obtain ⟨k7_0, k7_1, k7_2, k7_3, k7_4, k7_5, k7_6, k7_7, k7_8, k7_9⟩ := hx 7 M7 (by decide) (by decide) hM7 _ rfl
  have mkC := fun {lo hi : ℕ} (i : ℕ) (hi_lt : i < 10) (s : ℕ → ℤ) (hs : ∀ c < G.size, |s c| ≤ 1) (c1 : (CP M1 initB7 ^ 1).val ⟨i, hi_lt⟩ = sumK G 1 M1 s) (c2 : (CP M2 initB7 ^ 2).val ⟨i, hi_lt⟩ = sumK G 2 M2 s) (c3 : (CP M3 initB7 ^ 3).val ⟨i, hi_lt⟩ = sumK G 3 M3 s) (c4 : (CP M4 initB7 ^ 4).val ⟨i, hi_lt⟩ = sumK G 4 M4 s) (c5 : (CP M5 initB7 ^ 5).val ⟨i, hi_lt⟩ = sumK G 5 M5 s) (c6 : (CP M6 initB7 ^ 6).val ⟨i, hi_lt⟩ = sumK G 6 M6 s) (c7 : (CP M7 initB7 ^ 7).val ⟨i, hi_lt⟩ = sumK G 7 M7 s) (hlo : lo = finLo (b7GetLW i)) (hhi : hi = finHi (b7GetLW i)) => mkTPair G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 s hs _ ((hv1 i hi_lt).trans c1) ((hv2 i hi_lt).trans c2) ((hv3 i hi_lt).trans c3) ((hv4 i hi_lt).trans c4) ((hv5 i hi_lt).trans c5) ((hv6 i hi_lt).trans c6) ((hv7 i hi_lt).trans c7) (hlw i hi_lt) hlo hhi
  exact ⟨mkC 0 (by decide) (sgn 1 1 1) (SA 1 1 1) k1_0 k2_0 k3_0 k4_0 k5_0 k6_0 k7_0 (fLo 0 b7F0.2) (fHi 0 b7F0.2),
    mkC 1 (by decide) (sgn 2 1 1) (SA 2 1 1) k1_1 k2_1 k3_1 k4_1 k5_1 k6_1 k7_1 (fLo 1 b7F0.2) (fHi 1 b7F0.2),
    mkC 2 (by decide) (sgn 3 1 1) (SA 3 1 1) k1_2 k2_2 k3_2 k4_2 k5_2 k6_2 k7_2 (fLo 2 b7F0.2) (fHi 2 b7F0.2),
    mkC 3 (by decide) (sgn 4 1 1) (SA 4 1 1) k1_3 k2_3 k3_3 k4_3 k5_3 k6_3 k7_3 (fLo 3 b7F0.2) (fHi 3 b7F0.2),
    mkC 4 (by decide) (sgn 5 1 1) (SA 5 1 1) k1_4 k2_4 k3_4 k4_4 k5_4 k6_4 k7_4 (fLo 0 b7F1.2) (fHi 0 b7F1.2),
    mkC 5 (by decide) (sgn 6 1 1) (SA 6 1 1) k1_5 k2_5 k3_5 k4_5 k5_5 k6_5 k7_5 (fLo 1 b7F1.2) (fHi 1 b7F1.2),
    mkC 6 (by decide) (sgn 7 1 1) (SA 7 1 1) k1_6 k2_6 k3_6 k4_6 k5_6 k6_6 k7_6 (fLo 2 b7F1.2) (fHi 2 b7F1.2),
    mkC 7 (by decide) (sgn 8 1 1) (SA 8 1 1) k1_7 k2_7 k3_7 k4_7 k5_7 k6_7 k7_7 (fLo 3 b7F1.2) (fHi 3 b7F1.2),
    mkC 8 (by decide) (sgn 9 1 1) (SA 9 1 1) k1_8 k2_8 k3_8 k4_8 k5_8 k6_8 k7_8 (fLo 0 b7F2.2) (fHi 0 b7F2.2),
    mkC 9 (by decide) (sgn 10 1 1) (SA 10 1 1) k1_9 k2_9 k3_9 k4_9 k5_9 k6_9 k7_9 (fLo 1 b7F2.2) (fHi 1 b7F2.2)⟩



private theorem checkAll_sound {M96 loTab hiTab bias86 a x : ℕ} (pLo pHi : OutN)
    (hM96 : M96 = 2 ^ (96 * nodes)) (ha : a < 92) (hc : a.Coprime 92) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11)
    (hloTab : loTab = packed 96 (nodes - 1) (linAtS loLineW_q92 lastLoV_q92))
    (hhiTab : hiTab = packed 96 (nodes - 1) (linAtS hiLineW_q92 lastHiV_q92))
    (hbias : bias86 = ones 96 nodes * 2 ^ 86)
    (hpLo : castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortLoGen 92 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hpHi : castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range nodes, ((shortHiGen 92 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i))
    (hchk : checkAll loTab hiTab bias86 pLo pHi = true) :
    |A27AIntegerNode.psi 92 a x - (x : ℝ) / ((92 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
  set c := dl a
  unfold checkAll at hchk
  have hall := (allRange_eq 6 44 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall; simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk, hHiChk⟩ := hall
  rw [hbias] at hLoChk hHiChk
  have hphi : (92 : ℕ).totient = 44 := by decide
  have habs : ∀ k < nodes, |((92 : ℕ).totient : ℤ) * shortLoGen 92 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
      |((92 : ℕ).totient : ℤ) * shortHiGen 92 B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := fun k hk =>
    shortBox_abs_q 92 44 (by decide) (by decide) k hk a
  have hinvLo : ((invOut pLo c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((92 : ℕ).totient : ℤ) * shortLoGen 92 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pLo c hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 44 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hinvHi : ((invOut pHi c : ℕ) : ZMod M96) =
      ∑ i ∈ range nodes, ((((92 : ℕ).totient : ℤ) * shortHiGen 92 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [invOut_cast hM96.dvd pHi c hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ c hc_lt]
    have hsz : (tfQ (ZMod M96)).size = 44 := rfl
    rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  have hshLoW : md (96 * nodes) (Nat.add (invOut pLo c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((92 : ℕ).totient : ℤ) * shortLoGen 92 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (invOut pHi c) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((92 : ℕ).totient : ℤ) * shortHiGen 92 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, A27AScale17Boxes.Contains
      (boxWith 1 2 92 30 5 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 92 B0 logBin a (4 * (start + k))) (shortHiGen 92 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 92 : ℝ) * A27AIntegerNode.psi 92 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 92) (E := 30) (E0 := 5) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 92 B0 a _).1, (shortBox16_eq 92 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q92
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 92) (E := 30) (E0 := 5) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hloTab hhiTab hshLoW hshHiW hLoChk hHiChk hx10 hx11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q92 {a x : ℕ} (ha : a < 92) (hc : a.Coprime 92) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 92 a x - (x : ℝ) / ((92 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * nodes) → |A27AIntegerNode.psi 92 a x - (x : ℝ) / ((92 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
  intro M96 hM96
  have hv := verifyQ_ok; unfold verifyQ at hv
  simp only [bindZ_eq] at hv
  have hb0 := block0_sound hM96
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := block1_sound hM96
  have hb11 := block2_sound hM96
  obtain ⟨hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21⟩ := block3_sound hM96
  have hb22 := block4_sound hM96
  obtain ⟨hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31, hb32⟩ := block5_sound hM96
  have hb33 := block6_sound hM96
  obtain ⟨hb34, hb35, hb36, hb37, hb38, hb39, hb40, hb41, hb42, hb43⟩ := block7_sound hM96
  have hwrap : ∀ (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 : ℕ),
      tPair G M96 (sgn 0 0 0) l0 h0 → tPair G M96 (sgn 1 0 0) l1 h1 → tPair G M96 (sgn 2 0 0) l2 h2 → tPair G M96 (sgn 3 0 0) l3 h3 → tPair G M96 (sgn 4 0 0) l4 h4 → tPair G M96 (sgn 5 0 0) l5 h5 → tPair G M96 (sgn 6 0 0) l6 h6 → tPair G M96 (sgn 7 0 0) l7 h7 → tPair G M96 (sgn 8 0 0) l8 h8 → tPair G M96 (sgn 9 0 0) l9 h9 → tPair G M96 (sgn 10 0 0) l10 h10 → tPair G M96 (sgn 0 1 0) l11 h11 → tPair G M96 (sgn 1 1 0) l12 h12 → tPair G M96 (sgn 2 1 0) l13 h13 → tPair G M96 (sgn 3 1 0) l14 h14 → tPair G M96 (sgn 4 1 0) l15 h15 → tPair G M96 (sgn 5 1 0) l16 h16 → tPair G M96 (sgn 6 1 0) l17 h17 → tPair G M96 (sgn 7 1 0) l18 h18 → tPair G M96 (sgn 8 1 0) l19 h19 → tPair G M96 (sgn 9 1 0) l20 h20 → tPair G M96 (sgn 10 1 0) l21 h21 → tPair G M96 (sgn 0 0 1) l22 h22 → tPair G M96 (sgn 1 0 1) l23 h23 → tPair G M96 (sgn 2 0 1) l24 h24 → tPair G M96 (sgn 3 0 1) l25 h25 → tPair G M96 (sgn 4 0 1) l26 h26 → tPair G M96 (sgn 5 0 1) l27 h27 → tPair G M96 (sgn 6 0 1) l28 h28 → tPair G M96 (sgn 7 0 1) l29 h29 → tPair G M96 (sgn 8 0 1) l30 h30 → tPair G M96 (sgn 9 0 1) l31 h31 → tPair G M96 (sgn 10 0 1) l32 h32 → tPair G M96 (sgn 0 1 1) l33 h33 → tPair G M96 (sgn 1 1 1) l34 h34 → tPair G M96 (sgn 2 1 1) l35 h35 → tPair G M96 (sgn 3 1 1) l36 h36 → tPair G M96 (sgn 4 1 1) l37 h37 → tPair G M96 (sgn 5 1 1) l38 h38 → tPair G M96 (sgn 6 1 1) l39 h39 → tPair G M96 (sgn 7 1 1) l40 h40 → tPair G M96 (sgn 8 1 1) l41 h41 → tPair G M96 (sgn 9 1 1) l42 h42 → tPair G M96 (sgn 10 1 1) l43 h43 →
      checkAll (buildLinTabS loLineW_q92 lastLoV_q92) (buildLinTabS hiLineW_q92 lastHiV_q92) (ones 96 nodes * 2 ^ 86) ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩ = true →
      |A27AIntegerNode.psi 92 a x - (x : ℝ) / ((92 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
    fun l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 l38 l39 l40 l41 l42 l43 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 hchk =>
      let uL : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortLoGen 92 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      let uH : ℕ → ZMod M96 := fun c => ∑ i ∈ range nodes, ((shortHiGen 92 B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i
      checkAll_sound ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43⟩ hM96 ha hc hx10 hx11 linSpec_q92.1 linSpec_q92.2.1 rfl (Prod.ext (Prod.ext (Prod.ext ((a0.1.trans (fl0 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a1.1.trans (fl1 uL).symm) | 1, _ => (a2.1.trans (fl2 uL).symm) | 2, _ => (a3.1.trans (fl3 uL).symm) | 3, _ => (a4.1.trans (fl4 uL).symm) | 4, _ => (a5.1.trans (fl5 uL).symm) | 5, _ => (a6.1.trans (fl6 uL).symm) | 6, _ => (a7.1.trans (fl7 uL).symm) | 7, _ => (a8.1.trans (fl8 uL).symm) | 8, _ => (a9.1.trans (fl9 uL).symm) | 9, _ => (a10.1.trans (fl10 uL).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a11.1.trans (fl11 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a12.1.trans (fl12 uL).symm) | 1, _ => (a13.1.trans (fl13 uL).symm) | 2, _ => (a14.1.trans (fl14 uL).symm) | 3, _ => (a15.1.trans (fl15 uL).symm) | 4, _ => (a16.1.trans (fl16 uL).symm) | 5, _ => (a17.1.trans (fl17 uL).symm) | 6, _ => (a18.1.trans (fl18 uL).symm) | 7, _ => (a19.1.trans (fl19 uL).symm) | 8, _ => (a20.1.trans (fl20 uL).symm) | 9, _ => (a21.1.trans (fl21 uL).symm) | _ + 10, h => absurd h (by omega))))) (Prod.ext (Prod.ext ((a22.1.trans (fl22 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a23.1.trans (fl23 uL).symm) | 1, _ => (a24.1.trans (fl24 uL).symm) | 2, _ => (a25.1.trans (fl25 uL).symm) | 3, _ => (a26.1.trans (fl26 uL).symm) | 4, _ => (a27.1.trans (fl27 uL).symm) | 5, _ => (a28.1.trans (fl28 uL).symm) | 6, _ => (a29.1.trans (fl29 uL).symm) | 7, _ => (a30.1.trans (fl30 uL).symm) | 8, _ => (a31.1.trans (fl31 uL).symm) | 9, _ => (a32.1.trans (fl32 uL).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a33.1.trans (fl33 uL).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a34.1.trans (fl34 uL).symm) | 1, _ => (a35.1.trans (fl35 uL).symm) | 2, _ => (a36.1.trans (fl36 uL).symm) | 3, _ => (a37.1.trans (fl37 uL).symm) | 4, _ => (a38.1.trans (fl38 uL).symm) | 5, _ => (a39.1.trans (fl39 uL).symm) | 6, _ => (a40.1.trans (fl40 uL).symm) | 7, _ => (a41.1.trans (fl41 uL).symm) | 8, _ => (a42.1.trans (fl42 uL).symm) | 9, _ => (a43.1.trans (fl43 uL).symm) | _ + 10, h => absurd h (by omega)))))) (Prod.ext (Prod.ext (Prod.ext ((a0.2.trans (fl0 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a1.2.trans (fl1 uH).symm) | 1, _ => (a2.2.trans (fl2 uH).symm) | 2, _ => (a3.2.trans (fl3 uH).symm) | 3, _ => (a4.2.trans (fl4 uH).symm) | 4, _ => (a5.2.trans (fl5 uH).symm) | 5, _ => (a6.2.trans (fl6 uH).symm) | 6, _ => (a7.2.trans (fl7 uH).symm) | 7, _ => (a8.2.trans (fl8 uH).symm) | 8, _ => (a9.2.trans (fl9 uH).symm) | 9, _ => (a10.2.trans (fl10 uH).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a11.2.trans (fl11 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a12.2.trans (fl12 uH).symm) | 1, _ => (a13.2.trans (fl13 uH).symm) | 2, _ => (a14.2.trans (fl14 uH).symm) | 3, _ => (a15.2.trans (fl15 uH).symm) | 4, _ => (a16.2.trans (fl16 uH).symm) | 5, _ => (a17.2.trans (fl17 uH).symm) | 6, _ => (a18.2.trans (fl18 uH).symm) | 7, _ => (a19.2.trans (fl19 uH).symm) | 8, _ => (a20.2.trans (fl20 uH).symm) | 9, _ => (a21.2.trans (fl21 uH).symm) | _ + 10, h => absurd h (by omega))))) (Prod.ext (Prod.ext ((a22.2.trans (fl22 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a23.2.trans (fl23 uH).symm) | 1, _ => (a24.2.trans (fl24 uH).symm) | 2, _ => (a25.2.trans (fl25 uH).symm) | 3, _ => (a26.2.trans (fl26 uH).symm) | 4, _ => (a27.2.trans (fl27 uH).symm) | 5, _ => (a28.2.trans (fl28 uH).symm) | 6, _ => (a29.2.trans (fl29 uH).symm) | 7, _ => (a30.2.trans (fl30 uH).symm) | 8, _ => (a31.2.trans (fl31 uH).symm) | 9, _ => (a32.2.trans (fl32 uH).symm) | _ + 10, h => absurd h (by omega)))) (Prod.ext ((a33.2.trans (fl33 uH).symm)) ((CycP.ext fun ⟨i, hi⟩ => match i, hi with | 0, _ => (a34.2.trans (fl34 uH).symm) | 1, _ => (a35.2.trans (fl35 uH).symm) | 2, _ => (a36.2.trans (fl36 uH).symm) | 3, _ => (a37.2.trans (fl37 uH).symm) | 4, _ => (a38.2.trans (fl38 uH).symm) | 5, _ => (a39.2.trans (fl39 uH).symm) | 6, _ => (a40.2.trans (fl40 uH).symm) | 7, _ => (a41.2.trans (fl41 uH).symm) | 8, _ => (a42.2.trans (fl42 uH).symm) | 9, _ => (a43.2.trans (fl43 uH).symm) | _ + 10, h => absurd h (by omega)))))) hchk
  exact hwrap (blkL blk0.1 0) (g1 b1F0.1 0) (g1 b1F0.1 1) (g1 b1F0.1 2) (g1 b1F0.1 3) (g1 b1F1.1 0) (g1 b1F1.1 1) (g1 b1F1.1 2) (g1 b1F1.1 3) (g1 b1F2.1 0) (g1 b1F2.1 1) (blkL blk2.1 0) (g1 b3F0.1 0) (g1 b3F0.1 1) (g1 b3F0.1 2) (g1 b3F0.1 3) (g1 b3F1.1 0) (g1 b3F1.1 1) (g1 b3F1.1 2) (g1 b3F1.1 3) (g1 b3F2.1 0) (g1 b3F2.1 1) (blkL blk4.1 0) (g1 b5F0.1 0) (g1 b5F0.1 1) (g1 b5F0.1 2) (g1 b5F0.1 3) (g1 b5F1.1 0) (g1 b5F1.1 1) (g1 b5F1.1 2) (g1 b5F1.1 3) (g1 b5F2.1 0) (g1 b5F2.1 1) (blkL blk6.1 0) (g1 b7F0.1 0) (g1 b7F0.1 1) (g1 b7F0.1 2) (g1 b7F0.1 3) (g1 b7F1.1 0) (g1 b7F1.1 1) (g1 b7F1.1 2) (g1 b7F1.1 3) (g1 b7F2.1 0) (g1 b7F2.1 1) (blkH blk0.1 0) (g2 b1F0.1 0) (g2 b1F0.1 1) (g2 b1F0.1 2) (g2 b1F0.1 3) (g2 b1F1.1 0) (g2 b1F1.1 1) (g2 b1F1.1 2) (g2 b1F1.1 3) (g2 b1F2.1 0) (g2 b1F2.1 1) (blkH blk2.1 0) (g2 b3F0.1 0) (g2 b3F0.1 1) (g2 b3F0.1 2) (g2 b3F0.1 3) (g2 b3F1.1 0) (g2 b3F1.1 1) (g2 b3F1.1 2) (g2 b3F1.1 3) (g2 b3F2.1 0) (g2 b3F2.1 1) (blkH blk4.1 0) (g2 b5F0.1 0) (g2 b5F0.1 1) (g2 b5F0.1 2) (g2 b5F0.1 3) (g2 b5F1.1 0) (g2 b5F1.1 1) (g2 b5F1.1 2) (g2 b5F1.1 3) (g2 b5F2.1 0) (g2 b5F2.1 1) (blkH blk6.1 0) (g2 b7F0.1 0) (g2 b7F0.1 1) (g2 b7F0.1 2) (g2 b7F0.1 3) (g2 b7F1.1 0) (g2 b7F1.1 1) (g2 b7F1.1 2) (g2 b7F1.1 3) (g2 b7F2.1 0) (g2 b7F2.1 1) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23 hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31 hb32 hb33 hb34 hb35 hb36 hb37 hb38 hb39 hb40 hb41 hb42 hb43 hv

end Q92

theorem bound_q92 {a x : ℕ} (ha : a < 92) (hc : a.Coprime 92) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 92 a x - (x : ℝ) / ((92 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q92.bound_q92 ha hc hx10 hx11

end
end A27AMod92
