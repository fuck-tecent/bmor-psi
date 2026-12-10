import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist20.Scale
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D02
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D03
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D04
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModData.D05
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Mod44

namespace A27AMod04
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AShortBridge A27ACenter A27AIntegerNode A27AHistTile A27AScale20Edges A27AModCommon A27AHist20

noncomputable section
private abbrev sqE := @A27AModCommon.seqN_eq





private abbrev loLineW_q4 : ℕ := A27AMod04Lin.loLineW_q4
private abbrev hiLineW_q4 : ℕ := A27AMod04Lin.hiLineW_q4
private abbrev lastLoV_q4 : ℕ := A27AMod04Lin.lastLoV_q4
private abbrev lastHiV_q4 : ℕ := A27AMod04Lin.lastHiV_q4
private theorem S1_chkLast_ok : S1_chkLastS 1 1 22 5 2 regW39 lastLoV_q4 lastHiV_q4 = true := A27AMod04Lin.chkLast_ok
private theorem S1_chkBlk_all : ∀ b < S1_nBlks, S1_chkBlkS 1 1 22 5 2 regW39 loLineW_q4 hiLineW_q4 b = true := A27AMod04Lin.chkBlk_all

private theorem linSpec_q4 : S1_LinSpec 4 22 5 loLineW_q4 hiLineW_q4 lastLoV_q4 lastHiV_q4 (fun k => (allNonzeroDivs B0 (nodeX1 k)).card) (fun k => sumLogDivs (allNonzeroDivs B0 (nodeX1 k))) (fun k => (center B0 (nodeX1 k)).lo) (fun k => (center B0 (nodeX1 k)).hi) :=
  S1_linSpecS (q := 4) (qMulV := 1) (cMulV := 1) (E := 22) (E0 := 5) (phi := 2)
    (regW := regW39) (loLineW := loLineW_q4) (hiLineW := hiLineW_q4) (lastLoV := lastLoV_q4) (lastHiV := lastHiV_q4)
    (nzF := fun k => (allNonzeroDivs B0 (nodeX1 k)).card) (slF := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX1 k))) (ceLoF := fun k => (center B0 (nodeX1 k)).lo) (ceHiF := fun k => (center B0 (nodeX1 k)).hi)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hd1 hd2 =>
    ⟨fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX1 i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_lo_of_spec hj (regW39_spec hd1 hd2),
     fun j hj hlog => by rw [← A27ARegisters.center_use B0 (nodeX1 i), hlog, A27ARegisters.logBin17_B0]; exact centerUse_hi_of_spec hj (regW39_spec hd1 hd2),
     by rw [← A27ARegisters.nz_use B0 (nodeX1 i)]; exact (regW39_spec hd1 hd2).2.2.2.2.1.symm,
     by rw [← A27ARegisters.sumLogNz_use B0 (nodeX1 i)]; exact (regW39_spec hd1 hd2).2.2.2.2.2.symm⟩)
    S1_chkBlk_all S1_chkLast_ok

namespace Q4

private def rank0Q : ℕ → ℕ → ℕ := A27AEndpointRank.rank0 4
private def rank1Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 3 3 rank0Q
private def rank2Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 5 1 rank1Q
private def rank3Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 7 3 rank2Q
private def rank4Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 11 3 rank3Q
private def rank5Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 13 1 rank4Q
private def rank6Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 17 1 rank5Q
private def rank7Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 19 3 rank6Q
private def rank8Q : ℕ → ℕ → ℕ := A27AEndpointRank.step 4 23 3 rank7Q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev scan_ok : fastScanW 48 18 4 1021020 [3, 5, 7, 11, 13, 17] 92160 5553120 = true := by decide +kernel

private theorem points_mul_wheel (a : ℕ) (hc : a.Coprime 4) (t : ℝ) :
    A27ADensity.points 4 (2 * A27ALogShort.wheel) a t = A27ADensity.points 4 A27ALogShort.wheel a t := by
  ext m; simp only [A27ADensity.points, Finset.mem_filter, Nat.coprime_mul_iff_right]
  refine ⟨fun ⟨hi, ⟨_, hw⟩, hm⟩ => ⟨hi, hw, hm⟩, fun ⟨hi, hw, hm⟩ => ⟨hi, ⟨?_, hw⟩, hm⟩⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hm]; exact hc)).coprime_dvd_right (by decide : 2 ∣ 4)

set_option maxRecDepth 65536 in
private theorem density_ok : A27ADensity.ErrorBound 4 A27ALogShort.wheel ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (4 : ℕ).totient)) (22 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 4 4 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 4 12 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 4 60 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 4 420 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 4 4620 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 4 60060 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 4 1021020 rank6Q :=
    A27AEndpointRank.extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have hb0 : A27ADensity.ErrorBound 4 1021020 ((92160 : ℝ) / 1021020) ((5553120 : ℝ) / 1021020) :=
    A27ASparsePeriod.sound (by decide) (by decide) (by decide) h6
      (fastScanW_sound (W := 48) (d := 18) (ps := [3, 5, 7, 11, 13, 17]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h6 scan_ok)
  have hb1 := A27ADensity.lift (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime 1021020)
    (by decide : (19 : ℕ).Coprime 4) (by decide +kernel : A27ADensity.Invertible 4 19) hb0
  have hb2 := A27ADensity.lift (by decide : Nat.Prime 23) (by decide : (23 : ℕ).Coprime 19399380)
    (by decide : (23 : ℕ).Coprime 4) (by decide +kernel : A27ADensity.Invertible 4 23) hb1
  have hW : 19399380 * 23 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at hb2
  have hphi : (4 : ℕ).totient = 2 := by decide
  have hrho : ((92160 : ℝ) / 1021020) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ)) = ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (4 : ℕ).totient)) := by rw [hphi]; norm_num [phiWheel, A27ALogShort.wheel]
  have hE : 2 * (2 * (((5553120 : ℝ) / 1021020))) ≤ (22 : ℝ) := by norm_num
  intro a ha hc t ht
  have h := hb2 a ha hc t ht
  unfold A27ADensity.count at h ⊢; rw [points_mul_wheel a hc t] at h
  push_cast at h hrho ⊢
  rw [hrho] at h; exact h.trans hE

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ep_ok : ((List.range 4).all fun a => !decide (a.Coprime 4) ||
    decide (Int.natAbs ((((A27ALogShort.wheel * 2) : ℕ) : ℤ) * (rank8Q a B0 : ℤ) - (phiWheel : ℤ) * (B0 : ℤ)) ≤ 5 * (A27ALogShort.wheel * 2))) = true := by decide +kernel

private theorem endpoint_ok : A27ALong.EndpointBound 4 A27ALogShort.wheel B0 ((phiWheel : ℝ) / ((A27ALogShort.wheel : ℝ) * (4 : ℕ).totient)) (5 : ℝ) := by
  have h0 : A27AEndpointRank.RankCorrect 4 4 rank0Q := A27AEndpointRank.initial (by decide)
  have h1 : A27AEndpointRank.RankCorrect 4 12 rank1Q :=
    A27AEndpointRank.extend (p := 3) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 : A27AEndpointRank.RankCorrect 4 60 rank2Q :=
    A27AEndpointRank.extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 : A27AEndpointRank.RankCorrect 4 420 rank3Q :=
    A27AEndpointRank.extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  have h4 : A27AEndpointRank.RankCorrect 4 4620 rank4Q :=
    A27AEndpointRank.extend (p := 11) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 : A27AEndpointRank.RankCorrect 4 60060 rank5Q :=
    A27AEndpointRank.extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h4
  have h6 : A27AEndpointRank.RankCorrect 4 1021020 rank6Q :=
    A27AEndpointRank.extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h5
  have h7 : A27AEndpointRank.RankCorrect 4 19399380 rank7Q :=
    A27AEndpointRank.extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h6
  have h8 : A27AEndpointRank.RankCorrect 4 446185740 rank8Q :=
    A27AEndpointRank.extend (p := 23) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h7
  have hW : 446185740 = 2 * A27ALogShort.wheel := by decide
  rw [hW] at h8
  have hrw : A27AEndpointRank.RankCorrect 4 A27ALogShort.wheel rank8Q := fun a ha hc n => by
    have h := h8 a ha hc n; unfold A27ADensity.count at h ⊢; rwa [points_mul_wheel a hc (n : ℝ)] at h
  have hep := A27AEndpointRank.endpointBound_of_rank (num := phiWheel) (den := (A27ALogShort.wheel * 2)) (E0 := 5) (by decide) hrw ep_ok
  have hphi : (4 : ℕ).totient = 2 := by decide
  simpa only [hphi, Nat.cast_mul, Nat.cast_ofNat] using hep

private abbrev ndS : ℕ := 603610
private def resList : List ℕ := [1, 3]
private def dlList : List ℕ := [0, 0, 0, 1]
private def res (c : ℕ) : ℕ := resList.getD c 0
private def dl (r : ℕ) : ℕ := dlList.getD r 0
private def gop (a b : ℕ) : ℕ := (a + b) % 2
private def cdivQ : ℕ → ℕ → ℕ := cdivP 2 (fun _ _ => 0)
private abbrev Out (S : Type) [CommRing S] := T2 (S)
private def tfQ (S : Type) [CommRing S] : Tf S (Out S) := comp (stage2 _) (unitTf (Out S))
private def sgn (a0 c : ℕ) : ℤ := e2 a0 c
private theorem sgn_abs (a0 c : ℕ) (h0 : a0 < 2) (hc : c < 2) :
    |sgn a0 c| ≤ 1 := e2_abs a0 h0 c hc
private noncomputable def rowExp : ℕ → ℕ
  | 0 => Nat.add (Nat.add (er20_0.1) (er20_1.1)) (Nat.add (er20_4.1) (er20_5.1))
  | 1 => Nat.add (Nat.add (er20_2.1) (er20_3.1)) (Nat.add (er20_6.1) (er20_7.1))
  | _ => 0

private structure OutN where
  f0 : ℕ
  f1 : ℕ

private def castOut {M96 : ℕ} (x : OutN) : Out (ZMod M96) :=
  (((x.f0 : ℕ) : ZMod M96), ((x.f1 : ℕ) : ZMod M96))

private def invOutP (x : OutN) (c : ℕ) : ℕ :=
  if c = 0 then Nat.add (x.f0) (x.f1) else sb (96 * ndS) (x.f0) (x.f1)

set_option maxHeartbeats 4000000 in
private theorem invOutP_cast {M96 : ℕ} (hM96 : M96 ∣ 2 ^ (96 * ndS)) (x : OutN) (c : ℕ) (hc : c < 2) :
    ((invOutP x c : ℕ) : ZMod M96) = (tfQ (ZMod M96)).inv (castOut x) c := by
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  unfold invOutP tfQ comp unitTf stage2 castOut
  simp only [hAdd]
  interval_cases c <;> simp [sb_cast hM96]

private def P0 : List ℕ := [0,1]
private def P1 : List ℕ := [0]
private def N1 : List ℕ := [1]
section Fwd
variable {S : Type} [CommRing S]
private abbrev fw (u : ℕ → S) : Out S := (tfQ S).fwd u
private theorem fl0 (u : ℕ → S) : (fw u).1 = ∑ c ∈ range 2, (sgn 0 c : S) * u c := by rw [sum_sgn_sp u (sgn 0) P0 []]; simp [fw, tfQ, comp, unitTf, stage2, P0, List.sum_cons]
private theorem fl1 (u : ℕ → S) : (fw u).2 = ∑ c ∈ range 2, (sgn 1 c : S) * u c := by rw [sum_sgn_sp u (sgn 1) P1 N1]; simp [fw, tfQ, comp, unitTf, stage2, P1, N1, List.sum_cons]
end Fwd

private abbrev WS : ℕ := 4 * (nodes + 1) + 8
private abbrev mR4_S : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (WS + 4))) 1

private structure PhaseWin where
  c0 : ℕ × ℕ
  wBase : ℕ
deriving instance DecidableEq for PhaseWin

private def extK1_0 (mLow b1 z1 : ℕ) : ℕ × ℕ :=
  bindZ z1 fun z1 => bindZ (md (24 * len 1) (Nat.add b1 z1)) fun u1 =>
  lowPairZ mLow (1 * origin) 1 (len 1) (4 * start) u1

private def extK_0 (mLow wm4 bk k lk zk : ℕ) : PhaseWin :=
  bindZ zk fun zk => bindZ (md (24 * lk) (Nat.add bk zk)) fun uk =>
  bindPZ (lowPairZ mLow (k * origin) k lk (4 * start) uk) fun c0 =>
  let s0 := min lk (4 * start - (k * origin + k))
  bindZ (Nat.land (Nat.shiftRight uk (Nat.mul 24 s0)) wm4) fun wb => ⟨c0, wb⟩

private def mkPhaseLW0 (c1 : ℕ × ℕ) (p2 p3 p4 p5 p6 p7 : PhaseWin) : LeafWin :=
  bindZ mR_ext fun m3 =>
  mergeLevels c1
    ⟨p2.c0.1, p2.c0.2, Nat.land p2.wBase m3⟩ ⟨p3.c0.1, p3.c0.2, Nat.land p3.wBase m3⟩
    ⟨p4.c0.1, p4.c0.2, Nat.land p4.wBase m3⟩ ⟨p5.c0.1, p5.c0.2, Nat.land p5.wBase m3⟩
    ⟨p6.c0.1, p6.c0.2, Nat.land p6.wBase m3⟩ ⟨p7.c0.1, p7.c0.2, Nat.land p7.wBase m3⟩

private theorem phaseL0_extK_0 (k lk mLow bk zk : ℕ) :
    let pw := extK_0 mLow mR4_S bk k lk zk
    (⟨pw.c0.1, pw.c0.2, Nat.land pw.wBase mR_ext⟩ : LevelWin) = extractKG (4 * start) origin mLow mR_ext bk k lk zk := by
  dsimp only; unfold extK_0 extractKG sliceWin mR4_S mR_ext; simp only [bindZ_eq, bindPZ_eq]
  have h0 := sliceWin_of_base (W := WS) (s0 := min lk (4 * start - (k * origin + k))) (s := min lk (4 * start - (k * origin + k))) (raw := md (24 * lk) (Nat.add bk zk)) le_rfl (by omega)
  rw [Nat.sub_self, show Nat.mul 24 0 = 0 from rfl, show ∀ x : ℕ, Nat.shiftRight x 0 = x from fun _ => rfl] at h0
  rw [h0]

private theorem mkPhaseLW0_eq (mLow b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    mkPhaseLW0 (extK1_0 mLow b1 z1)
      (extK_0 mLow mR4_S b2 2 (len 2) z2) (extK_0 mLow mR4_S b3 3 (len 3) z3)
      (extK_0 mLow mR4_S b4 4 (len 4) z4) (extK_0 mLow mR4_S b5 5 (len 5) z5)
      (extK_0 mLow mR4_S b6 6 (len 6) z6) (extK_0 mLow mR4_S b7 7 (len 7) z7) =
    extractLeafWin mLow mR_ext b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 := by
  unfold mkPhaseLW0 extractLeafWin; simp only [bindZ_eq]
  have h1 : extK1_0 mLow b1 z1 = extractK1G (4 * start) origin (len 1) mLow b1 z1 := by
    unfold extK1_0 extractK1G; simp only [bindZ_eq]
  rw [h1, phaseL0_extK_0 2 (len 2), phaseL0_extK_0 3 (len 3), phaseL0_extK_0 4 (len 4),
      phaseL0_extK_0 5 (len 5), phaseL0_extK_0 6 (len 6), phaseL0_extK_0 7 (len 7),
      ← mergeLevels_extract_eq]

private noncomputable def fLoS (lw : LeafWin) : ℕ := md (96 * ndS) (finishLeafWinLoG nodes (4 * start) origin (len 2) (len 4) (len 6) biasLoPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 17 5 0) lw)
private noncomputable def fHiS (lw : LeafWin) : ℕ := md (96 * ndS) (finishLeafWinHiG nodes (4 * start) origin (len 3) (len 5) (len 7) biasHiPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 17 5 0) lw)
private def s0_S (k : ℕ) : ℕ := min (len k) (4 * start - (k * origin + k))
private noncomputable def oS_D : ℕ := Nat.shiftRight ones96D.1 96
private noncomputable def rS_D : ℕ := md (96 * ndS) ramp96D.1
private noncomputable def stepCore (prev c3 c5 c7 c2 c4 c6 c0 d7 i0 g2 g3 g4 g5 g6 g7 : ℕ) : ℕ :=
  bindZ oS_D fun o3 =>
  bindZ rS_D fun r3 =>
  bindZ (140 * g3 + 84 * g5 + 60 * g7) fun pSl =>
  bindZ (210 * g2 + 105 * g4 + 70 * g6) fun nSl =>
  bindZ (fastLetChunks 17 5 0 ((pSl + Nat.shiftLeft o3 34) - nSl)) fun fl =>
  bindZ (140 * c3 * g3 + 84 * c5 * g5 + 60 * c7 * g7) fun pC =>
  bindZ (210 * c2 * g2 + 105 * c4 * g4 + 70 * c6 * g6) fun nC =>
  bindZ (Nat.shiftLeft (Nat.shiftRight o3 (Nat.mul 96 i0)) (Nat.mul 96 i0)) fun o7 =>
  bindZ (Nat.shiftLeft (Nat.shiftRight r3 (Nat.mul 96 i0)) (Nat.mul 96 i0)) fun x7 =>
  let pos := prev + pC + 4 * fl + c0 * o3
  let neg := nC + 63317213184 * r3 + (503316480 * d7) * o7 + 2013265920 * x7
  md (96 * ndS) (sb (96 * ndS) pos neg)
private noncomputable def stepLo (r lo w2 w3 w4 w5 w6 w7 : ℕ) : ℕ :=
  let b := 4 * start + r + 1
  let off7 := 7 * origin + 7 - b
  let i0 := (off7 + 3) / 4
  bindZ (Nat.shiftRight m96D.1 192) fun m0 =>
  bindZ (Nat.land (Nat.shiftRight w2 (Nat.mul 24 (b - 2 * origin - s0_S 2))) m0) fun g2 =>
  bindZ (Nat.land (Nat.shiftRight w3 (Nat.mul 24 (b - 3 * origin - 3 - s0_S 3))) m0) fun g3 =>
  bindZ (Nat.land (Nat.shiftRight w4 (Nat.mul 24 (b - 4 * origin - s0_S 4))) m0) fun g4 =>
  bindZ (Nat.land (Nat.shiftRight w5 (Nat.mul 24 (b - 5 * origin - 5 - s0_S 5))) m0) fun g5 =>
  bindZ (Nat.land (Nat.shiftRight w6 (Nat.mul 24 (b - 6 * origin - s0_S 6))) m0) fun g6 =>
  bindZ (Nat.land (Nat.shiftLeft w7 (Nat.mul 24 off7)) m0) fun g7 =>
  stepCore lo (b - 3) (b - 5) (b - 7) (b + 2) (b + 4) (b + 6) (8388608 * (161 * b + 2100)) (b - 7) i0 g2 g3 g4 g5 g6 g7
private noncomputable def stepHi (r hi w2 w3 w4 w5 w6 w7 : ℕ) : ℕ :=
  let b := 4 * start + r + 1
  let off7 := 7 * origin - b
  let i0 := (off7 + 3) / 4
  bindZ (Nat.shiftRight m96D.1 192) fun m0 =>
  bindZ (Nat.land (Nat.shiftRight w2 (Nat.mul 24 (b - 2 * origin - 2 - s0_S 2))) m0) fun g2 =>
  bindZ (Nat.land (Nat.shiftRight w3 (Nat.mul 24 (b - 3 * origin - s0_S 3))) m0) fun g3 =>
  bindZ (Nat.land (Nat.shiftRight w4 (Nat.mul 24 (b - 4 * origin - 4 - s0_S 4))) m0) fun g4 =>
  bindZ (Nat.land (Nat.shiftRight w5 (Nat.mul 24 (b - 5 * origin - s0_S 5))) m0) fun g5 =>
  bindZ (Nat.land (Nat.shiftRight w6 (Nat.mul 24 (b - 6 * origin - 6 - s0_S 6))) m0) fun g6 =>
  bindZ (Nat.land (Nat.shiftLeft w7 (Nat.mul 24 off7)) m0) fun g7 =>
  stepCore hi (b + 3) (b + 5) (b + 7) (b - 2) (b - 4) (b - 6) (8388608 * (161 * b - 2100)) (b + 7) i0 g2 g3 g4 g5 g6 g7

private def initB0Fn (r : ℕ → ℕ) : ℕ := sumL r P0
private noncomputable def initB0 : ℕ := initB0Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S1 : { r : ℕ × ℕ // r = (bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 natOpsZ lenBits initB0 fun v1 => extK1_0 mLow b1 v1) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 natOpsZ lenBits initB0 fun v1 => extK1_0 mLow b1 v1) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S2 : { r : ℕ × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 natOpsZ lenBits initB0 fun v2 t2_3 => (t2_3, extK_0 mLow wm4 b2 2 (len 2) v2)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 natOpsZ lenBits initB0 fun v2 t2_3 => (t2_3, extK_0 mLow wm4 b2 2 (len 2) v2)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S3 : { r : ℕ × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 natOpsZ lenBits initB0 b0S2.1.1 fun v3 t3_5 => (t3_5, extK_0 mLow wm4 b3 3 (len 3) v3)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 natOpsZ lenBits initB0 b0S2.1.1 fun v3 t3_5 => (t3_5, extK_0 mLow wm4 b3 3 (len 3) v3)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S4 : { r : ℕ × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 natOpsZ lenBits b0S2.1.1 fun v4 t4_7 => (t4_7, extK_0 mLow wm4 b4 4 (len 4) v4)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 natOpsZ lenBits b0S2.1.1 fun v4 t4_7 => (t4_7, extK_0 mLow wm4 b4 4 (len 4) v4)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S5 : { r : PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 natOpsZ lenBits b0S2.1.1 b0S3.1.1 fun v5 => extK_0 mLow wm4 b5 5 (len 5) v5) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 natOpsZ lenBits b0S2.1.1 b0S3.1.1 fun v5 => extK_0 mLow wm4 b5 5 (len 5) v5) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0S67 : { r : PhaseWin × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 natOpsZ lenBits b0S3.1.1 b0S4.1.1 fun v6 v7 => (extK_0 mLow wm4 b6 6 (len 6) v6, extK_0 mLow wm4 b7 7 (len 7) v7)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 natOpsZ lenBits b0S3.1.1 b0S4.1.1 fun v6 v7 => (extK_0 mLow wm4 b6 6 (len 6) v6, extK_0 mLow wm4 b7 7 (len 7) v7)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo0 : { x : ℕ // x = fLoS (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) } := by refine ⟨?v, haveI _x : ?v = fLoS (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi0 : { x : ℕ // x = fHiS (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) } := by refine ⟨?v, haveI _x : ?v = fHiS (mkPhaseLW0 b0S1.1 b0S2.1.2 b0S3.1.2 b0S4.1.2 b0S5.1 b0S67.1.1 b0S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo1 : { x : ℕ // x = stepLo 0 b0Lo0.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo 0 b0Lo0.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi1 : { x : ℕ // x = stepHi 0 b0Hi0.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi 0 b0Hi0.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo2 : { x : ℕ // x = stepLo 1 b0Lo1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo 1 b0Lo1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi2 : { x : ℕ // x = stepHi 1 b0Hi1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi 1 b0Hi1.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Lo3 : { x : ℕ // x = stepLo 2 b0Lo2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo 2 b0Lo2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b0Hi3 : { x : ℕ // x = stepHi 2 b0Hi2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi 2 b0Hi2.1 b0S2.1.2.wBase b0S3.1.2.wBase b0S4.1.2.wBase b0S5.1.wBase b0S67.1.1.wBase b0S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
private def initB1Fn (r : ℕ → ℕ) : ℕ := sb (24 * len 2) (sumL r P1) (sumL r N1)
private noncomputable def initB1 : ℕ := initB1Fn rowExp
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S1 : { r : ℕ × ℕ // r = (bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 natOpsZ lenBits initB1 fun v1 => extK1_0 mLow b1 v1) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 natOpsZ lenBits initB1 fun v1 => extK1_0 mLow b1 v1) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S2 : { r : ℕ × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 natOpsZ lenBits initB1 fun v2 t2_3 => (t2_3, extK_0 mLow wm4 b2 2 (len 2) v2)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 natOpsZ lenBits initB1 fun v2 t2_3 => (t2_3, extK_0 mLow wm4 b2 2 (len 2) v2)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S3 : { r : ℕ × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 natOpsZ lenBits initB1 b1S2.1.1 fun v3 t3_5 => (t3_5, extK_0 mLow wm4 b3 3 (len 3) v3)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 natOpsZ lenBits initB1 b1S2.1.1 fun v3 t3_5 => (t3_5, extK_0 mLow wm4 b3 3 (len 3) v3)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S4 : { r : ℕ × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 natOpsZ lenBits b1S2.1.1 fun v4 t4_7 => (t4_7, extK_0 mLow wm4 b4 4 (len 4) v4)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 natOpsZ lenBits b1S2.1.1 fun v4 t4_7 => (t4_7, extK_0 mLow wm4 b4 4 (len 4) v4)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S5 : { r : PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 natOpsZ lenBits b1S2.1.1 b1S3.1.1 fun v5 => extK_0 mLow wm4 b5 5 (len 5) v5) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 natOpsZ lenBits b1S2.1.1 b1S3.1.1 fun v5 => extK_0 mLow wm4 b5 5 (len 5) v5) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1S67 : { r : PhaseWin × PhaseWin // r = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 natOpsZ lenBits b1S3.1.1 b1S4.1.1 fun v6 v7 => (extK_0 mLow wm4 b6 6 (len 6) v6, extK_0 mLow wm4 b7 7 (len 7) v7)) } := by refine ⟨?v, haveI _x : ?v = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 natOpsZ lenBits b1S3.1.1 b1S4.1.1 fun v6 v7 => (extK_0 mLow wm4 b6 6 (len 6) v6, extK_0 mLow wm4 b7 7 (len 7) v7)) := (by conv => rhs; reduce); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo0 : { x : ℕ // x = fLoS (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) } := by refine ⟨?v, haveI _x : ?v = fLoS (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi0 : { x : ℕ // x = fHiS (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) } := by refine ⟨?v, haveI _x : ?v = fHiS (mkPhaseLW0 b1S1.1 b1S2.1.2 b1S3.1.2 b1S4.1.2 b1S5.1 b1S67.1.1 b1S67.1.2) := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo1 : { x : ℕ // x = stepLo 0 b1Lo0.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo 0 b1Lo0.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi1 : { x : ℕ // x = stepHi 0 b1Hi0.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi 0 b1Hi0.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo2 : { x : ℕ // x = stepLo 1 b1Lo1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo 1 b1Lo1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi2 : { x : ℕ // x = stepHi 1 b1Hi1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi 1 b1Hi1.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Lo3 : { x : ℕ // x = stepLo 2 b1Lo2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepLo 2 b1Lo2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b1Hi3 : { x : ℕ // x = stepHi 2 b1Hi2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase } := by refine ⟨?v, haveI _x : ?v = stepHi 2 b1Hi2.1 b1S2.1.2.wBase b1S3.1.2.wBase b1S4.1.2.wBase b1S5.1.wBase b1S67.1.1.wBase b1S67.1.2.wBase := (by conv => rhs; whnf); ?_⟩; decide +kernel

private def checkP0 (bias86 loTab0 hiTab0 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 2 0 fun c =>
    allLe ndS loTab0 (md (96 * ndS) (Nat.add (invOutP pLo c) bias86)) &&
    allLe ndS (md (96 * ndS) (Nat.add (invOutP pHi c) bias86)) hiTab0

private def checkP1 (bias86 loTab1 hiTab1 : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 2 0 fun c =>
    allLe (ndS - 1) loTab1 (md (96 * (ndS - 1)) (md (96 * ndS) (Nat.add (invOutP pLo c) bias86))) &&
    allLe (ndS - 1) ((md (96 * ndS) (Nat.add (invOutP pHi c) bias86)) >>> 96) hiTab1

private def checkPTail (bias86 loTab hiTab : ℕ) (pLo pHi : OutN) : Bool :=
  allRange 6 2 0 fun c =>
    allLe (ndS - 1) loTab ((md (96 * ndS) (Nat.add (invOutP pLo c) bias86)) >>> 96) &&
    allLe (ndS - 1) ((md (96 * ndS) (Nat.add (invOutP pHi c) bias86)) >>> 96) hiTab

private noncomputable def verifyP0 : Bool :=
  bindZ (S1_buildLinTabPhase 0 loLineW_q4 lastLoV_q4) fun loTab0 =>
  bindZ (S1_buildLinTabPhase 0 hiLineW_q4 lastHiV_q4) fun hiTab0 =>
  checkP0 (oS_D * 2 ^ 86) loTab0 hiTab0 ⟨b0Lo2.1, b1Lo2.1⟩ ⟨b0Hi3.1, b1Hi3.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP0_ok : verifyP0 = true := by decide +kernel

private noncomputable def verifyP1 : Bool :=
  bindZ (S1_buildLinTabPhase 1 loLineW_q4 lastLoV_q4) fun loTab1 =>
  bindZ (S1_buildLinTabPhase 1 hiLineW_q4 lastHiV_q4) fun hiTab1 =>
  checkP1 (oS_D * 2 ^ 86) loTab1 hiTab1 ⟨b0Lo3.1, b1Lo3.1⟩ ⟨b0Hi0.1, b1Hi0.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP1_ok : verifyP1 = true := by decide +kernel

private noncomputable def verifyP2 : Bool :=
  bindZ (S1_buildLinTabPhase 2 loLineW_q4 lastLoV_q4) fun loTab2 =>
  bindZ (S1_buildLinTabPhase 2 hiLineW_q4 lastHiV_q4) fun hiTab2 =>
  checkPTail (oS_D * 2 ^ 86) loTab2 hiTab2 ⟨b0Lo0.1, b1Lo0.1⟩ ⟨b0Hi1.1, b1Hi1.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP2_ok : verifyP2 = true := by decide +kernel

private noncomputable def verifyP3 : Bool :=
  bindZ (S1_buildLinTabPhase 3 loLineW_q4 lastLoV_q4) fun loTab3 =>
  bindZ (S1_buildLinTabPhase 3 hiLineW_q4 lastHiV_q4) fun hiTab3 =>
  checkPTail (oS_D * 2 ^ 86) loTab3 hiTab3 ⟨b0Lo1.1, b1Lo1.1⟩ ⟨b0Hi2.1, b1Hi2.1⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev verifyP3_ok : verifyP3 = true := by decide +kernel

private def G : GroupSpec 4 :=
  mkGroupSpec 2 res dl gop cdivQ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private theorem dl_spec_all : ∀ r < 4, r.Coprime 4 → dl r < 2 ∧ res (dl r) = r := G.dl_spec
private theorem SA (a0 : ℕ) (h0 : a0 < 2 := by decide) : ∀ c < G.size, |sgn a0 c| ≤ 1 := fun c hc => sgn_abs a0 c h0 hc

private theorem rowExp_eq (c : ℕ) (hc : c < 2) :
    rowExp c = packed 24 n1 (fun i => count 4 B0 logBin 1 (res c) (origin + i)) := by
  have he (u r : ℕ) (hu : u < unitSlots.length) (hs : unitSlots.getD u 0 = r) (hr : r < 24) :
      expRow u = packed 24 n1 (fun i => count 24 B0 logBin 1 r (origin + i)) :=
    expRow_eq_packed u r hu hs hr
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  interval_cases c
  · dsimp only [rowExp, res, resList, List.getD]
    rw [er20_0.2, er20_1.2, er20_4.2, er20_5.2, he 0 1 (by decide) (by decide) (by decide), he 1 5 (by decide) (by decide) (by decide), he 4 13 (by decide) (by decide) (by decide), he 5 17 (by decide) (by decide) (by decide)]
    simp only [hadd]; rw [pack_add, pack_add, pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 4) (M := 24) (B := B0) (k := 1) (a := 1) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [1, 5, 13, 17] (by decide) (by decide) (by decide)
    change _ = count 4 B0 logBin 1 1 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring
  · dsimp only [rowExp, res, resList, List.getD]
    rw [er20_2.2, er20_3.2, er20_6.2, er20_7.2, he 2 7 (by decide) (by decide) (by decide), he 3 11 (by decide) (by decide) (by decide), he 6 19 (by decide) (by decide) (by decide), he 7 23 (by decide) (by decide) (by decide)]
    simp only [hadd]; rw [pack_add, pack_add, pack_add]; apply same_pack; intro i _
    have hsum := count_eq_sum_dvd_list (q := 4) (M := 24) (B := B0) (k := 1) (a := 3) (i := origin + i) (bin := logBin) (by decide) (by decide) (by decide) [7, 11, 19, 23] (by decide) (by decide) (by decide)
    change _ = count 4 B0 logBin 1 3 (origin + i)
    rw [hsum]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring

set_option maxRecDepth 65536 in
private theorem eval_rowExp_eq (c : ℕ) (hc : c < 2) :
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
  have hpw : packed 24 n1 (tp G B0 bin0 1 c).coeff = packed 24 n1 (fun i => count 4 B0 logBin 1 (res c) (origin + i)) := by
    apply same_pack; intro i _
    rw [tp_coeff G B0 bin0 1 c i hc, count_shift logBin atom_ge_origin, Nat.one_mul]; rfl
  rw [hev, hpw, rowExp_eq c hc]

private abbrev R1 (M c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) 1 c).eval (2 ^ 24) : ℕ) : ZMod M)
private abbrev RK (M k c : ℕ) : ZMod M := (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)
private theorem hre_M (M : ℕ) : ∀ c < 2, ((rowExp c : ℕ) : ZMod M) = R1 M c := fun c hc => by rw [eval_rowExp_eq c hc]
private theorem tf_k (M k : ℕ) (hk : 1 ≤ k) : (tfQ (ZMod M)).fwd (RK M k) = ((tfQ (ZMod M)).fwd (R1 M)) ^ k :=
  tf_fwd_tp_eval G (tfQ (ZMod M)) rfl rfl B0 (fun m => logBin m - origin) (2 ^ 24) k hk

private abbrev pPair (M96 r : ℕ) (sgnF : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  ((lo : ℕ) : ZMod M96) = ∑ c ∈ range 2, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((shortLoGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
  ((hi : ℕ) : ZMod M96) = ∑ c ∈ range 2, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((shortHiGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i

private theorem mask96_shr192 :
    Nat.shiftRight (A27AW96.mask96 (nodes + 1) 24) 192 = packed 96 ndS (fun _ => 2 ^ 24 - 1) := by
  change A27ALanes.mask 96 (nodes + 1) 24 >>> (96 + 96) = _
  rw [Nat.shiftRight_add, mask_eq 96 (nodes + 1) 24 (by decide),
      packed_tail_96 (by decide : 1 ≤ nodes + 1) _ (fun _ _ => by decide),
      Nat.add_sub_cancel,
      packed_tail_96 (by decide : 1 ≤ nodes) _ (fun _ _ => by decide)]
  rfl

private theorem oS_D_eq : oS_D = ones 96 ndS := by
  unfold oS_D; change ones96D.1 >>> 96 = _
  rw [ones96D.2, ones_eq 96 nodes (by decide), ones_eq 96 ndS (by decide),
      packed_tail_96 (by decide : 1 ≤ nodes) _ (fun _ _ => by decide)]
  rfl

private theorem rS_D_packed : rS_D = packed 96 ndS (fun i => i) := by
  unfold rS_D
  have hr : ramp96D.1 = packed 96 nodes (fun i => i) := by
    rw [ramp96D_eq, fastApply_eq, ones96D.2, ones_eq 96 nodes (by decide),
        A27AStride4Fast.fastLet_eq 96 _ deg (by decide), A27AIndexed.fast_eq deg 96 _ (by decide),
        A27AIndexed.weighted_length deg 96 nodes (by decide) (by decide) _ (fun _ _ => by decide)]
    apply same_pack; intro i _; simp
  rw [hr]; exact md_packed_take (by decide : ndS ≤ nodes) (fun i => i) (fun i hi => by dsimp only [nodes] at hi ⊢; omega)

private theorem land_shr_mask96_eq {n s0v sh : ℕ} (hs : s0v + sh + 4 * (ndS - 1) < n)
    (hw : sh + 4 * (ndS - 1) < WS + 4) (g : ℕ → ℕ) (hg : Fits 24 n g) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight (packed 24 n g) (Nat.mul 24 s0v)) mR4_S) (Nat.mul 24 sh))
      (Nat.shiftRight (A27AW96.mask96 (nodes + 1) 24) 192) =
      packed 96 ndS (fun i => g (s0v + sh + 4 * i)) := by
  rw [mask96_shr192]; exact land_shr_mask96_gen hs hw g hg

private theorem land_shl_mask96_eq {n off7 i0 : ℕ} (hi0 : i0 = (off7 + 3) / 4)
    (hn : 4 * (ndS - 1) - off7 < n) (hw : 4 * (ndS - 1) - off7 < WS + 4) (g : ℕ → ℕ) (hg : Fits 24 n g) :
    Nat.land (Nat.shiftLeft (Nat.land (Nat.shiftRight (packed 24 n g) (Nat.mul 24 0)) mR4_S) (Nat.mul 24 off7))
      (Nat.shiftRight (A27AW96.mask96 (nodes + 1) 24) 192) =
      packed 96 ndS (fun i => if i < i0 then 0 else g (4 * i - off7)) := by
  rw [mask96_shr192]; exact land_shl_mask96_gen hi0 hn hw g hg

private theorem fastLetChunks_packed96 {d c n : ℕ} (hcd : c * 2 ^ d ≤ 2 ^ deg) (hn : n ≤ c * 2 ^ d)
    (g : ℕ → ℕ) (hg : Fits 96 n g) :
    fastLetChunks d c 0 (packed 96 n g) = packed 96 n (fun i => i * g i) := by
  have hlt : packed 96 n g < 2 ^ (96 * (c * 2 ^ d)) := by
    have hb := word_bound (2 ^ 96) n g (Nat.two_pow_pos 96) hg
    rw [← pow_mul] at hb
    exact hb.trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.mul_le_mul_left 96 hn))
  rw [fastLetChunks_eq (D := deg) hcd hlt,
      A27AStride4Fast.fastLet_eq 96 _ deg (by decide), A27AIndexed.fast_eq deg 96 _ (by decide)]
  exact A27AIndexed.weighted_length deg 96 n (by decide) (le_trans hn hcd) g hg

private abbrev sgC (sgnF : ℕ → ℤ) (k t : ℕ) : ℤ :=
  ∑ c ∈ range 2, sgnF c * (count 4 B0 logBin k (res c) t : ℤ)

private abbrev wOf (sgnF : ℕ → ℤ) (k M v : ℕ) : Prop :=
  ((v : ℕ) : ZMod M) = ∑ t ∈ range (len k), (sgC sgnF k (k * origin + t) : ZMod M) * ((2 ^ 24 : ℕ) : ZMod M) ^ t

private theorem unbias_extK_wBase {sgnF : ℕ → ℤ} {k Mk vk : ℕ} (hsgn : ∀ c < G.size, |sgnF c| ≤ 1) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (hMk : Mk = 2 ^ lenBits k) (hzk : wOf sgnF k Mk vk) :
    let g : ℕ → ℕ := fun t => (sgC sgnF k (k * origin + t) + (2 ^ 23 : ℤ)).toNat
    (extK_0 mW_ext mR4_S (bV k) k (len k) vk).wBase =
      Nat.land (Nat.shiftRight (packed 24 (len k) g) (Nat.mul 24 (s0_S k))) mR4_S ∧
    Fits 24 (len k) g ∧
    ∀ t < len k, ((g t : ℕ) : ℤ) = sgC sgnF k (k * origin + t) + (2 ^ 23 : ℤ) := by
  intro g
  have hbd : ∀ t < len k, |sgC sgnF k (k * origin + t)| < (2 ^ 23 : ℤ) := fun t ht =>
    signed_sum_lt hk1 hk7 ht res sgnF hsgn G.res_inj G.res_lt
  have hzk' : ((vk : ℕ) : ZMod (2 ^ (24 * len k))) =
      ∑ t ∈ range (len k), (sgC sgnF k (k * origin + t) : ZMod (2 ^ (24 * len k))) * ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * len k))) ^ t := by
    have hlb : lenBits k = 24 * len k := rfl
    rwa [hMk, hlb] at hzk
  have hu : md (24 * len k) (Nat.add (bV k) vk) = packed 24 (len k) g := by
    rw [show Nat.add (bV k) vk = Nat.add vk (ones 24 (len k) * 2 ^ 23) from Nat.add_comm _ _]
    exact A27AFourier.unbias_eq (by decide) (by decide) hbd hzk'
  refine ⟨?_, fun t ht => by have := abs_lt.mp (hbd t ht); dsimp only [g]; omega,
          fun t ht => by have := abs_lt.mp (hbd t ht); dsimp only [g]; omega⟩
  unfold extK_0 s0_S; simp only [bindZ_eq, bindPZ_eq]; rw [hu]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem stepCore_cast {M96 prev c3 c5 c7 c2 c4 c6 c0 d7 i0 : ℕ}
    (hM96 : M96 = 2 ^ (96 * ndS))
    (g2 g3 g4 g5 g6 g7 : ℕ → ℕ)
    (hg2 : Fits 24 ndS g2) (hg3 : Fits 24 ndS g3) (hg4 : Fits 24 ndS g4)
    (hg5 : Fits 24 ndS g5) (hg6 : Fits 24 ndS g6) (hg7 : Fits 24 ndS g7)
    (P : ℕ → ZMod M96)
    (hprev : ((prev : ℕ) : ZMod M96) = ∑ i ∈ range ndS, P i * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) :
    ((stepCore prev c3 c5 c7 c2 c4 c6 c0 d7 i0
        (packed 96 ndS g2) (packed 96 ndS g3) (packed 96 ndS g4)
        (packed 96 ndS g5) (packed 96 ndS g6) (packed 96 ndS g7) : ℕ) : ZMod M96) =
    ∑ i ∈ range ndS, (P i +
      (140 * (c3 : ZMod M96) * (g3 i : ZMod M96) + 84 * (c5 : ZMod M96) * (g5 i : ZMod M96) + 60 * (c7 : ZMod M96) * (g7 i : ZMod M96) +
       4 * (i : ZMod M96) * (140 * (g3 i : ZMod M96) + 84 * (g5 i : ZMod M96) + 60 * (g7 i : ZMod M96) + (2 ^ 34 : ZMod M96) -
                            (210 * (g2 i : ZMod M96) + 105 * (g4 i : ZMod M96) + 70 * (g6 i : ZMod M96))) +
       (c0 : ZMod M96) -
       (210 * (c2 : ZMod M96) * (g2 i : ZMod M96) + 105 * (c4 : ZMod M96) * (g4 i : ZMod M96) + 70 * (c6 : ZMod M96) * (g6 i : ZMod M96) +
        63317213184 * (i : ZMod M96) + (503316480 * (d7 : ZMod M96) + 2013265920 * (i : ZMod M96)) * (if i < i0 then (0 : ZMod M96) else 1)))) *
      ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  unfold stepCore; simp only [bindZ_eq]
  have hsh34 : Nat.shiftLeft oS_D 34 = packed 96 ndS (fun _ => 2 ^ 34) := by
    change oS_D <<< 34 = _
    rw [oS_D_eq, ones_eq 96 ndS (by decide), Nat.shiftLeft_eq, pack_scale]
    apply same_pack; intro i _; simp
  have hpSl : 140 * packed 96 ndS g3 + 84 * packed 96 ndS g5 + 60 * packed 96 ndS g7 =
      packed 96 ndS (fun i => 140 * g3 i + 84 * g5 i + 60 * g7 i) := by
    rw [Nat.mul_comm 140, Nat.mul_comm 84, Nat.mul_comm 60, pack_scale, pack_scale, pack_scale, pack_add, pack_add]
    apply same_pack; intro i _; ring
  have hnSl : 210 * packed 96 ndS g2 + 105 * packed 96 ndS g4 + 70 * packed 96 ndS g6 =
      packed 96 ndS (fun i => 210 * g2 i + 105 * g4 i + 70 * g6 i) := by
    rw [Nat.mul_comm 210, Nat.mul_comm 105, Nat.mul_comm 70, pack_scale, pack_scale, pack_scale, pack_add, pack_add]
    apply same_pack; intro i _; ring
  have hdiff_le : ∀ i < ndS, 210 * g2 i + 105 * g4 i + 70 * g6 i ≤ 140 * g3 i + 84 * g5 i + 60 * g7 i + 2 ^ 34 := fun i hi => by
    have := hg2 i hi; have := hg4 i hi; have := hg6 i hi; omega
  have hdiff_fit : Fits 96 ndS (fun i => 140 * g3 i + 84 * g5 i + 60 * g7 i + 2 ^ 34 - (210 * g2 i + 105 * g4 i + 70 * g6 i)) := fun i hi => by
    dsimp only; have := hg3 i hi; have := hg5 i hi; have := hg7 i hi; omega
  rw [hpSl, hnSl, hsh34, pack_add, pack_sub 96 ndS _ _ hdiff_le, fastLetChunks_packed96 (by decide : 5 * 2 ^ 17 ≤ 2 ^ deg) (by decide : ndS ≤ 5 * 2 ^ 17) _ hdiff_fit,
      oS_D_eq, ones_eq 96 ndS (by decide), rS_D_packed,
      mask_tail96_gen (nd := ndS) (fun _ => 1) (fun _ _ => by dsimp only; decide),
      mask_tail96_gen (nd := ndS) (fun i => i) (fun i hi => by dsimp only [ndS] at hi ⊢; omega),
      md_cast hM96.dvd, sb_cast hM96.dvd]
  simp only [Nat.cast_add, Nat.cast_mul, hprev, packed, A27AWords.word, Nat.cast_sum, Nat.cast_pow]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  have hmul_w : ∀ (a x w : ZMod M96), a * (x * w) = (a * x) * w := fun a x w => (mul_assoc a x w).symm
  simp_rw [hmul_w]
  rw [show ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 w : ZMod M96),
      x0 * w + (x1 * w + x2 * w + x3 * w) + x4 * w + x5 * w -
      ((x6 * w + x7 * w + x8 * w) + x9 * w + x10 * w + x11 * w) =
      (x0 + (x1 + x2 + x3 + x4 + x5 - (x6 + x7 + x8 + x9 + x10 + x11))) * w by intros; ring]
  refine congrArg (· * _) (congrArg (P i + ·) ?_)
  rw [Nat.cast_sub (hdiff_le i hi')]
  by_cases hlt : i < i0 <;> simp only [hlt, ite_true, ite_false] <;> push_cast <;> ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem stepLo_sound {M96 M2 M3 M4 M5 M6 M7 r lo lo' v2 v3 v4 v5 v6 v7 : ℕ} {sgnF : ℕ → ℤ}
    (hr : r < 3) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1) (hM96 : M96 = 2 ^ (96 * ndS))
    (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3) (hM4 : M4 = 2 ^ lenBits 4)
    (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (hprev : ((lo : ℕ) : ZMod M96) = ∑ c ∈ range 2, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((shortLoGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (hz2 : wOf sgnF 2 M2 v2) (hz3 : wOf sgnF 3 M3 v3) (hz4 : wOf sgnF 4 M4 v4)
    (hz5 : wOf sgnF 5 M5 v5) (hz6 : wOf sgnF 6 M6 v6) (hz7 : wOf sgnF 7 M7 v7)
    (hstep : lo' = stepLo r lo
      (extK_0 mW_ext mR4_S (bV 2) 2 (len 2) v2).wBase (extK_0 mW_ext mR4_S (bV 3) 3 (len 3) v3).wBase
      (extK_0 mW_ext mR4_S (bV 4) 4 (len 4) v4).wBase (extK_0 mW_ext mR4_S (bV 5) 5 (len 5) v5).wBase
      (extK_0 mW_ext mR4_S (bV 6) 6 (len 6) v6).wBase (extK_0 mW_ext mR4_S (bV 7) 7 (len 7) v7).wBase) :
    ((lo' : ℕ) : ZMod M96) = ∑ c ∈ range 2, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((shortLoGen 4 B0 logBin (res c) (4 * (start + i) + (r + 1)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  obtain ⟨hw2, hfit2, hval2⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM2 hz2
  obtain ⟨hw3, hfit3, hval3⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM3 hz3
  obtain ⟨hw4, hfit4, hval4⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM4 hz4
  obtain ⟨hw5, hfit5, hval5⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM5 hz5
  obtain ⟨hw6, hfit6, hval6⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM6 hz6
  obtain ⟨hw7, hfit7, hval7⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM7 hz7
  set b := 4 * start + r + 1; set off7 := 7 * origin + 7 - b; set i0 := (off7 + 3) / 4
  have hs2 : s0_S 2 = 17082622 := by decide
  have hs3 : s0_S 3 = 13551757 := by decide
  have hs4 : s0_S 4 = 10020892 := by decide
  have hs5 : s0_S 5 = 6490027 := by decide
  have hs6 : s0_S 6 = 2959162 := by decide
  have hs7 : s0_S 7 = 0 := by decide
  have hl2 : len 2 = 19497065 := rfl; have hl3 : len 3 = 15966201 := rfl
  have hl4 : len 4 = 12435337 := rfl; have hl5 : len 5 = 8904473 := rfl
  have hl6 : len 6 = 5373609 := rfl; have hl7 : len 7 = 1842745 := rfl
  rw [hstep]; unfold stepLo; simp only [bindZ_eq]
  change ((stepCore lo (b - 3) (b - 5) (b - 7) (b + 2) (b + 4) (b + 6) (8388608 * (161 * b + 2100)) (b - 7) i0
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 2) 2 (len 2) v2).wBase (Nat.mul 24 (b - 2 * origin - s0_S 2))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 3) 3 (len 3) v3).wBase (Nat.mul 24 (b - 3 * origin - 3 - s0_S 3))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 4) 4 (len 4) v4).wBase (Nat.mul 24 (b - 4 * origin - s0_S 4))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 5) 5 (len 5) v5).wBase (Nat.mul 24 (b - 5 * origin - 5 - s0_S 5))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 6) 6 (len 6) v6).wBase (Nat.mul 24 (b - 6 * origin - s0_S 6))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftLeft (extK_0 mW_ext mR4_S (bV 7) 7 (len 7) v7).wBase (Nat.mul 24 off7)) (Nat.shiftRight m96D.1 192)) : ℕ) : ZMod M96) = _
  rw [hw2, hw3, hw4, hw5, hw6, hw7, hs2, hs3, hs4, hs5, hs6, hs7, m96D.2,
      land_shr_mask96_eq (by rw [hl2]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit2,
      land_shr_mask96_eq (by rw [hl3]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit3,
      land_shr_mask96_eq (by rw [hl4]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit4,
      land_shr_mask96_eq (by rw [hl5]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit5,
      land_shr_mask96_eq (by rw [hl6]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit6,
      land_shl_mask96_eq (i0 := i0) rfl (by rw [hl7]; dsimp only [off7, b, start, origin, ndS]; omega) (by dsimp only [off7, b, start, origin, ndS, nodes, WS]; omega) _ hfit7]
  rw [stepCore_cast hM96 _ _ _ _ _ _
        (fun i hi => hfit2 _ (by rw [hl2]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit3 _ (by rw [hl3]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit4 _ (by rw [hl4]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit5 _ (by rw [hl5]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit6 _ (by rw [hl6]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => if h : i < i0 then by simp [h] else by simp only [h, ite_false]; exact hfit7 _ (by rw [hl7]; dsimp only [off7, b, i0, start, origin, ndS] at hi h ⊢; omega))
        _ (hprev.trans (sumP_swap_gen (nd := ndS) sgnF _)), sumP_swap_gen (nd := ndS) sgnF]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  refine congrArg (· * _) ?_
  have hstep_c : ∑ c ∈ range 2, (sgnF c : ZMod M96) * ((shortLoGen 4 B0 logBin (res c) (4 * (start + i) + (r + 1)) : ℤ) : ZMod M96) =
      (∑ c ∈ range 2, (sgnF c : ZMod M96) * ((shortLoGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96)) +
      (140 * ((b + 4 * i - 3 : ℕ) : ZMod M96) * (sgC sgnF 3 (b + 4 * i - 3) : ZMod M96) +
        84 * ((b + 4 * i - 5 : ℕ) : ZMod M96) * (sgC sgnF 5 (b + 4 * i - 5) : ZMod M96) +
        60 * (if i < i0 then (0 : ZMod M96) else ((b + 4 * i - 7 : ℕ) : ZMod M96) * (sgC sgnF 7 (b + 4 * i - 7) : ZMod M96)) -
       210 * ((b + 4 * i + 2 : ℕ) : ZMod M96) * (sgC sgnF 2 (b + 4 * i) : ZMod M96) -
       105 * ((b + 4 * i + 4 : ℕ) : ZMod M96) * (sgC sgnF 4 (b + 4 * i) : ZMod M96) -
        70 * ((b + 4 * i + 6 : ℕ) : ZMod M96) * (sgC sgnF 6 (b + 4 * i) : ZMod M96)) := by
    have hpt : 4 * (start + i) + (r + 1) = (4 * (start + i) + r) + 1 := by omega
    rw [hpt]; simp_rw [shortLoGen_step_gen (start := start) atom_ge_origin atom_le_topBin (by decide) (by decide) hr]
    have hb_eq : 4 * start + r + 1 = b := rfl
    have hi0_eq : (7 * origin + 7 - b + 3) / 4 = i0 := rfl
    by_cases hlt : i < i0 <;> (
      simp only [hlt, ite_true, ite_false, hb_eq, hi0_eq, sgC, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro c _; push_cast; ring)
  rw [hstep_c]
  refine congrArg (_ + ·) ?_
  have toZ : ∀ {n : ℕ} {z : ℤ}, ((n : ℕ) : ℤ) = z + 2 ^ 23 → (n : ZMod M96) = (z : ZMod M96) + 2 ^ 23 := fun h => by
    have := congrArg (Int.cast : ℤ → ZMod M96) h
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using this
  have hv2 := toZ (by have h1 := hval2 (17082622 + (b - 2 * origin - 17082622) + 4 * i) (by rw [hl2]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 2 * origin + (17082622 + (b - 2 * origin - 17082622) + 4 * i) = b + 4 * i by dsimp only [b, start, origin]; omega] at h1)
  have hv3 := toZ (by have h1 := hval3 (13551757 + (b - 3 * origin - 3 - 13551757) + 4 * i) (by rw [hl3]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 3 * origin + (13551757 + (b - 3 * origin - 3 - 13551757) + 4 * i) = b + 4 * i - 3 by dsimp only [b, start, origin]; omega] at h1)
  have hv4 := toZ (by have h1 := hval4 (10020892 + (b - 4 * origin - 10020892) + 4 * i) (by rw [hl4]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 4 * origin + (10020892 + (b - 4 * origin - 10020892) + 4 * i) = b + 4 * i by dsimp only [b, start, origin]; omega] at h1)
  have hv5 := toZ (by have h1 := hval5 (6490027 + (b - 5 * origin - 5 - 6490027) + 4 * i) (by rw [hl5]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 5 * origin + (6490027 + (b - 5 * origin - 5 - 6490027) + 4 * i) = b + 4 * i - 5 by dsimp only [b, start, origin]; omega] at h1)
  have hv6 := toZ (by have h1 := hval6 (2959162 + (b - 6 * origin - 2959162) + 4 * i) (by rw [hl6]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 6 * origin + (2959162 + (b - 6 * origin - 2959162) + 4 * i) = b + 4 * i by dsimp only [b, start, origin]; omega] at h1)
  dsimp only
  rw [Nat.cast_sub (by dsimp only [b, start]; omega : 3 ≤ b), Nat.cast_sub (by dsimp only [b, start]; omega : 5 ≤ b),
      Nat.cast_sub (by dsimp only [b, start]; omega : 7 ≤ b), Nat.cast_sub (by dsimp only [b, start]; omega : 3 ≤ b + 4 * i),
      Nat.cast_sub (by dsimp only [b, start]; omega : 5 ≤ b + 4 * i), Nat.cast_sub (by dsimp only [b, start]; omega : 7 ≤ b + 4 * i),
      hv2, hv3, hv4, hv5, hv6]
  by_cases hlt : i < i0
  · simp only [hlt, ite_true]; push_cast; ring
  · have hv7 := toZ (by have h1 := hval7 (4 * i - off7) (by rw [hl7]; dsimp only [off7, b, i0, start, origin, ndS] at hi' hlt ⊢; omega); rwa [show 7 * origin + (4 * i - off7) = b + 4 * i - 7 by dsimp only [off7, b, i0, start, origin] at hlt ⊢; omega] at h1)
    simp only [hlt, ite_false, hv7]; push_cast; ring

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem stepHi_sound {M96 M2 M3 M4 M5 M6 M7 r hi hi' v2 v3 v4 v5 v6 v7 : ℕ} {sgnF : ℕ → ℤ}
    (hr : r < 3) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1) (hM96 : M96 = 2 ^ (96 * ndS))
    (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3) (hM4 : M4 = 2 ^ lenBits 4)
    (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (hprev : ((hi : ℕ) : ZMod M96) = ∑ c ∈ range 2, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((shortHiGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (hz2 : wOf sgnF 2 M2 v2) (hz3 : wOf sgnF 3 M3 v3) (hz4 : wOf sgnF 4 M4 v4)
    (hz5 : wOf sgnF 5 M5 v5) (hz6 : wOf sgnF 6 M6 v6) (hz7 : wOf sgnF 7 M7 v7)
    (hstep : hi' = stepHi r hi
      (extK_0 mW_ext mR4_S (bV 2) 2 (len 2) v2).wBase (extK_0 mW_ext mR4_S (bV 3) 3 (len 3) v3).wBase
      (extK_0 mW_ext mR4_S (bV 4) 4 (len 4) v4).wBase (extK_0 mW_ext mR4_S (bV 5) 5 (len 5) v5).wBase
      (extK_0 mW_ext mR4_S (bV 6) 6 (len 6) v6).wBase (extK_0 mW_ext mR4_S (bV 7) 7 (len 7) v7).wBase) :
    ((hi' : ℕ) : ZMod M96) = ∑ c ∈ range 2, (sgnF c : ZMod M96) * ∑ i ∈ range ndS, ((shortHiGen 4 B0 logBin (res c) (4 * (start + i) + (r + 1)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  obtain ⟨hw2, hfit2, hval2⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM2 hz2
  obtain ⟨hw3, hfit3, hval3⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM3 hz3
  obtain ⟨hw4, hfit4, hval4⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM4 hz4
  obtain ⟨hw5, hfit5, hval5⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM5 hz5
  obtain ⟨hw6, hfit6, hval6⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM6 hz6
  obtain ⟨hw7, hfit7, hval7⟩ := unbias_extK_wBase hsgn (by decide) (by decide) hM7 hz7
  set b := 4 * start + r + 1; set off7 := 7 * origin - b; set i0 := (off7 + 3) / 4
  have hs2 : s0_S 2 = 17082622 := by decide
  have hs3 : s0_S 3 = 13551757 := by decide
  have hs4 : s0_S 4 = 10020892 := by decide
  have hs5 : s0_S 5 = 6490027 := by decide
  have hs6 : s0_S 6 = 2959162 := by decide
  have hs7 : s0_S 7 = 0 := by decide
  have hl2 : len 2 = 19497065 := rfl; have hl3 : len 3 = 15966201 := rfl
  have hl4 : len 4 = 12435337 := rfl; have hl5 : len 5 = 8904473 := rfl
  have hl6 : len 6 = 5373609 := rfl; have hl7 : len 7 = 1842745 := rfl
  rw [hstep]; unfold stepHi; simp only [bindZ_eq]
  change ((stepCore hi (b + 3) (b + 5) (b + 7) (b - 2) (b - 4) (b - 6) (8388608 * (161 * b - 2100)) (b + 7) i0
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 2) 2 (len 2) v2).wBase (Nat.mul 24 (b - 2 * origin - 2 - s0_S 2))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 3) 3 (len 3) v3).wBase (Nat.mul 24 (b - 3 * origin - s0_S 3))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 4) 4 (len 4) v4).wBase (Nat.mul 24 (b - 4 * origin - 4 - s0_S 4))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 5) 5 (len 5) v5).wBase (Nat.mul 24 (b - 5 * origin - s0_S 5))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftRight (extK_0 mW_ext mR4_S (bV 6) 6 (len 6) v6).wBase (Nat.mul 24 (b - 6 * origin - 6 - s0_S 6))) (Nat.shiftRight m96D.1 192))
    (Nat.land (Nat.shiftLeft (extK_0 mW_ext mR4_S (bV 7) 7 (len 7) v7).wBase (Nat.mul 24 off7)) (Nat.shiftRight m96D.1 192)) : ℕ) : ZMod M96) = _
  rw [hw2, hw3, hw4, hw5, hw6, hw7, hs2, hs3, hs4, hs5, hs6, hs7, m96D.2,
      land_shr_mask96_eq (by rw [hl2]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit2,
      land_shr_mask96_eq (by rw [hl3]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit3,
      land_shr_mask96_eq (by rw [hl4]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit4,
      land_shr_mask96_eq (by rw [hl5]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit5,
      land_shr_mask96_eq (by rw [hl6]; dsimp only [b, start, origin, ndS]; omega) (by dsimp only [b, start, origin, ndS, nodes, WS]; omega) _ hfit6,
      land_shl_mask96_eq (i0 := i0) rfl (by rw [hl7]; dsimp only [off7, b, start, origin, ndS]; omega) (by dsimp only [off7, b, start, origin, ndS, nodes, WS]; omega) _ hfit7]
  rw [stepCore_cast hM96 _ _ _ _ _ _
        (fun i hi => hfit2 _ (by rw [hl2]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit3 _ (by rw [hl3]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit4 _ (by rw [hl4]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit5 _ (by rw [hl5]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => hfit6 _ (by rw [hl6]; dsimp only [b, start, origin, ndS] at hi ⊢; omega))
        (fun i hi => if h : i < i0 then by simp [h] else by simp only [h, ite_false]; exact hfit7 _ (by rw [hl7]; dsimp only [off7, b, i0, start, origin, ndS] at hi h ⊢; omega))
        _ (hprev.trans (sumP_swap_gen (nd := ndS) sgnF _)), sumP_swap_gen (nd := ndS) sgnF]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  refine congrArg (· * _) ?_
  have hstep_c : ∑ c ∈ range 2, (sgnF c : ZMod M96) * ((shortHiGen 4 B0 logBin (res c) (4 * (start + i) + (r + 1)) : ℤ) : ZMod M96) =
      (∑ c ∈ range 2, (sgnF c : ZMod M96) * ((shortHiGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96)) +
      (140 * ((b + 4 * i + 3 : ℕ) : ZMod M96) * (sgC sgnF 3 (b + 4 * i) : ZMod M96) +
        84 * ((b + 4 * i + 5 : ℕ) : ZMod M96) * (sgC sgnF 5 (b + 4 * i) : ZMod M96) +
        60 * (if i < i0 then (0 : ZMod M96) else ((b + 4 * i + 7 : ℕ) : ZMod M96) * (sgC sgnF 7 (b + 4 * i) : ZMod M96)) -
       210 * ((b + 4 * i - 2 : ℕ) : ZMod M96) * (sgC sgnF 2 (b + 4 * i - 2) : ZMod M96) -
       105 * ((b + 4 * i - 4 : ℕ) : ZMod M96) * (sgC sgnF 4 (b + 4 * i - 4) : ZMod M96) -
        70 * ((b + 4 * i - 6 : ℕ) : ZMod M96) * (sgC sgnF 6 (b + 4 * i - 6) : ZMod M96)) := by
    have hpt : 4 * (start + i) + (r + 1) = (4 * (start + i) + r) + 1 := by omega
    rw [hpt]; simp_rw [shortHiGen_step_gen (start := start) atom_ge_origin atom_le_topBin (by decide) (by decide) hr]
    have hb_eq : 4 * start + r + 1 = b := rfl
    have hi0_eq : (7 * origin - b + 3) / 4 = i0 := rfl
    by_cases hlt : i < i0 <;> (
      simp only [hlt, ite_true, ite_false, hb_eq, hi0_eq, sgC, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro c _; push_cast; ring)
  rw [hstep_c]
  refine congrArg (_ + ·) ?_
  have toZ : ∀ {n : ℕ} {z : ℤ}, ((n : ℕ) : ℤ) = z + 2 ^ 23 → (n : ZMod M96) = (z : ZMod M96) + 2 ^ 23 := fun h => by
    have := congrArg (Int.cast : ℤ → ZMod M96) h
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using this
  have hv2 := toZ (by have h1 := hval2 (17082622 + (b - 2 * origin - 2 - 17082622) + 4 * i) (by rw [hl2]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 2 * origin + (17082622 + (b - 2 * origin - 2 - 17082622) + 4 * i) = b + 4 * i - 2 by dsimp only [b, start, origin]; omega] at h1)
  have hv3 := toZ (by have h1 := hval3 (13551757 + (b - 3 * origin - 13551757) + 4 * i) (by rw [hl3]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 3 * origin + (13551757 + (b - 3 * origin - 13551757) + 4 * i) = b + 4 * i by dsimp only [b, start, origin]; omega] at h1)
  have hv4 := toZ (by have h1 := hval4 (10020892 + (b - 4 * origin - 4 - 10020892) + 4 * i) (by rw [hl4]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 4 * origin + (10020892 + (b - 4 * origin - 4 - 10020892) + 4 * i) = b + 4 * i - 4 by dsimp only [b, start, origin]; omega] at h1)
  have hv5 := toZ (by have h1 := hval5 (6490027 + (b - 5 * origin - 6490027) + 4 * i) (by rw [hl5]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 5 * origin + (6490027 + (b - 5 * origin - 6490027) + 4 * i) = b + 4 * i by dsimp only [b, start, origin]; omega] at h1)
  have hv6 := toZ (by have h1 := hval6 (2959162 + (b - 6 * origin - 6 - 2959162) + 4 * i) (by rw [hl6]; dsimp only [b, start, origin, ndS] at hi' ⊢; omega); rwa [show 6 * origin + (2959162 + (b - 6 * origin - 6 - 2959162) + 4 * i) = b + 4 * i - 6 by dsimp only [b, start, origin]; omega] at h1)
  dsimp only
  rw [Nat.cast_mul 8388608, Nat.cast_sub (by dsimp only [b, start]; omega : 2 ≤ b), Nat.cast_sub (by dsimp only [b, start]; omega : 4 ≤ b),
      Nat.cast_sub (by dsimp only [b, start]; omega : 6 ≤ b), Nat.cast_sub (by dsimp only [b, start]; omega : 2 ≤ b + 4 * i),
      Nat.cast_sub (by dsimp only [b, start]; omega : 4 ≤ b + 4 * i), Nat.cast_sub (by dsimp only [b, start]; omega : 6 ≤ b + 4 * i),
      Nat.cast_sub (by dsimp only [b, start]; omega : 2100 ≤ 161 * b),
      hv2, hv3, hv4, hv5, hv6]
  by_cases hlt : i < i0
  · simp only [hlt, ite_true]; push_cast; ring
  · have hv7 := toZ (by have h1 := hval7 (4 * i - off7) (by rw [hl7]; dsimp only [off7, b, i0, start, origin, ndS] at hi' hlt ⊢; omega); rwa [show 7 * origin + (4 * i - off7) = b + 4 * i by dsimp only [off7, b, i0, start, origin] at hlt ⊢; omega] at h1)
    simp only [hlt, ite_false, hv7]; push_cast; ring

set_option maxRecDepth 65536 in
private theorem mkPhasePair0 {M96 M1 M2 M3 M4 M5 M6 M7 lo hi : ℕ}
    (hM96 : M96 = 2 ^ (96 * ndS))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    (lw : LeafWin) {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : wOf sgnF 1 M1 z1) (hz2 : wOf sgnF 2 M2 z2) (hz3 : wOf sgnF 3 M3 z3)
    (hz4 : wOf sgnF 4 M4 z4) (hz5 : wOf sgnF 5 M5 z5) (hz6 : wOf sgnF 6 M6 z6) (hz7 : wOf sgnF 7 M7 z7)
    (hlw : lw = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7)
    (hlo : lo = fLoS lw) (hhi : hi = fHiS lw) :
    pPair M96 0 sgnF lo hi := by
  have hfl : ∀ z < 2 ^ (96 * (5 * 2 ^ 17)), fastLetChunks 17 5 0 z = A27AStride4Fast.fastLet 96 z deg 1 0 :=
    fun z hz => fastLetChunks_eq (by decide) hz
  have hlo' : lo = md (96 * ndS) (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).1 := by
    rw [hlo]; unfold fLoS finishLeafWin; rw [finishLeafWinLoG_eq (by decide) ones96D.2 hfl lw]
  have hhi' : hi = md (96 * ndS) (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).2 := by
    rw [hhi]; unfold fHiS finishLeafWin; rw [finishLeafWinHiG_eq (by decide) ones96D.2 hfl lw]
  rw [hlw] at hlo' hhi'
  obtain ⟨Mn, hMn⟩ : ∃ M, M = 2 ^ (96 * nodes) := ⟨_, rfl⟩
  have hfe := finishLeafWin_extract_cast hMn rfl rfl m96D.2 ones96D.2 rfl (ramp96D_eq)
    (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7
  have hbV : ∀ k, bV k = ones 24 (len k) * 2 ^ 23 := fun _ => rfl
  have wPush : ∀ {k M v : ℕ}, wOf sgnF k M v →
      ((v : ℕ) : ZMod M) = ∑ t ∈ range (len k),
        (∑ c ∈ range 2, (sgnF c : ZMod M) * ((count 4 B0 logBin k (res c) (k * origin + t) : ℤ) : ZMod M)) * ((2 ^ 24 : ℕ) : ZMod M) ^ t :=
    fun h => h.trans (Finset.sum_congr rfl fun _ _ => congrArg (· * _) (by
      simp only [sgC, Int.cast_sum, Int.cast_mul]))
  have hcs := coordStep_cast (q := 4) (sz := 2) res sgnF hsgn G.res_inj G.res_lt
    hM1 hM2 hM3 hM4 hM5 hM6 hM7 hMn (hbV 1) (hbV 2) (hbV 3) (hbV 4) (hbV 5) (hbV 6) (hbV 7)
    (wPush hz1) (wPush hz2) (wPush hz3) (wPush hz4) (wPush hz5) (wPush hz6) (wPush hz7)
  refine ⟨?_, ?_⟩
  · rw [hlo']; exact cast_zmod_ndS_gen (ndS := ndS) (nodes := nodes) (by decide) hM96 hMn (fun c i => shortLoGen 4 B0 logBin (res c) (4 * (start + i))) sgnF (hfe.1.trans hcs.1)
  · rw [hhi']; exact cast_zmod_ndS_gen (ndS := ndS) (nodes := nodes) (by decide) hM96 hMn (fun c i => shortHiGen 4 B0 logBin (res c) (4 * (start + i))) sgnF (hfe.2.trans hcs.2)

set_option maxRecDepth 65536 in
private theorem finish_4phase_coord {M96 M1 M2 M3 M4 M5 M6 M7 : ℕ}
    (hM96 : M96 = 2 ^ (96 * ndS))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    {v1 v2 v3 v4 v5 v6 v7 : ℕ}
    (hz1 : wOf sgnF 1 M1 v1) (hz2 : wOf sgnF 2 M2 v2) (hz3 : wOf sgnF 3 M3 v3) (hz4 : wOf sgnF 4 M4 v4)
    (hz5 : wOf sgnF 5 M5 v5) (hz6 : wOf sgnF 6 M6 v6) (hz7 : wOf sgnF 7 M7 v7)
    (s1 : ℕ × ℕ) (p2 p3 p4 p5 p6 p7 : PhaseWin)
    (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : ℕ)
    (hs1 : s1 = extK1_0 mW_ext (bV 1) v1)
    (hp2 : p2 = extK_0 mW_ext mR4_S (bV 2) 2 (len 2) v2)
    (hp3 : p3 = extK_0 mW_ext mR4_S (bV 3) 3 (len 3) v3)
    (hp4 : p4 = extK_0 mW_ext mR4_S (bV 4) 4 (len 4) v4)
    (hp5 : p5 = extK_0 mW_ext mR4_S (bV 5) 5 (len 5) v5)
    (hp6 : p6 = extK_0 mW_ext mR4_S (bV 6) 6 (len 6) v6)
    (hp7 : p7 = extK_0 mW_ext mR4_S (bV 7) 7 (len 7) v7)
    (hlo0 : lo0 = fLoS (mkPhaseLW0 s1 p2 p3 p4 p5 p6 p7))
    (hhi0 : hi0 = fHiS (mkPhaseLW0 s1 p2 p3 p4 p5 p6 p7))
    (hlo1 : lo1 = stepLo 0 lo0 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hhi1 : hi1 = stepHi 0 hi0 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hlo2 : lo2 = stepLo 1 lo1 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hhi2 : hi2 = stepHi 1 hi1 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hlo3 : lo3 = stepLo 2 lo2 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase)
    (hhi3 : hi3 = stepHi 2 hi2 p2.wBase p3.wBase p4.wBase p5.wBase p6.wBase p7.wBase) :
    pPair M96 0 sgnF lo0 hi0 ∧ pPair M96 1 sgnF lo1 hi1 ∧ pPair M96 2 sgnF lo2 hi2 ∧ pPair M96 3 sgnF lo3 hi3 := by
  have hlw0 : mkPhaseLW0 s1 p2 p3 p4 p5 p6 p7 =
      extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) v1 v2 v3 v4 v5 v6 v7 := by
    rw [hs1, hp2, hp3, hp4, hp5, hp6, hp7]; exact mkPhaseLW0_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hp2, hp3, hp4, hp5, hp6, hp7] at hlo1 hhi1 hlo2 hhi2 hlo3 hhi3
  have hp0 : pPair M96 0 sgnF lo0 hi0 := mkPhasePair0 hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 sgnF hsgn _ hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlw0 hlo0 hhi0
  have hp1 : pPair M96 1 sgnF lo1 hi1 :=
    ⟨stepLo_sound (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp0.1 hz2 hz3 hz4 hz5 hz6 hz7 hlo1,
     stepHi_sound (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp0.2 hz2 hz3 hz4 hz5 hz6 hz7 hhi1⟩
  have hp2 : pPair M96 2 sgnF lo2 hi2 :=
    ⟨stepLo_sound (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp1.1 hz2 hz3 hz4 hz5 hz6 hz7 hlo2,
     stepHi_sound (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp1.2 hz2 hz3 hz4 hz5 hz6 hz7 hhi2⟩
  have hp3 : pPair M96 3 sgnF lo3 hi3 :=
    ⟨stepLo_sound (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp2.1 hz2 hz3 hz4 hz5 hz6 hz7 hlo3,
     stepHi_sound (by decide) hsgn hM96 hM2 hM3 hM4 hM5 hM6 hM7 hp2.2 hz2 hz3 hz4 hz5 hz6 hz7 hhi3⟩
  exact ⟨hp0, hp1, hp2, hp3⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem blk_phase_sound_S {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS))
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1) (x : ℕ)
    (s1 : ℕ × ℕ) (s2 s3 s4 : ℕ × PhaseWin) (s5 : PhaseWin) (s67 : PhaseWin × PhaseWin)
    (lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : ℕ)
    (hs1 : s1 = (bindZ mW_ext fun mLow => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 => step1 natOpsZ lenBits x fun v1 => extK1_0 mLow b1 v1))
    (hs2 : s2 = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 => step2 natOpsZ lenBits x fun v2 t2_3 => (t2_3, extK_0 mLow wm4 b2 2 (len 2) v2)))
    (hs3 : s3 = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 => step3 natOpsZ lenBits x s2.1 fun v3 t3_5 => (t3_5, extK_0 mLow wm4 b3 3 (len 3) v3)))
    (hs4 : s4 = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 => step4 natOpsZ lenBits s2.1 fun v4 t4_7 => (t4_7, extK_0 mLow wm4 b4 4 (len 4) v4)))
    (hs5 : s5 = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 5)) 23) fun b5 => step5 natOpsZ lenBits s2.1 s3.1 fun v5 => extK_0 mLow wm4 b5 5 (len 5) v5))
    (hs67 : s67 = (bindZ mW_ext fun mLow => bindZ mR4_S fun wm4 => bindZ (Nat.shiftLeft (ones 24 (len 6)) 23) fun b6 => bindZ (Nat.shiftRight b6 (Nat.mul 24 (len 6 - len 7))) fun b7 => step67 natOpsZ lenBits s3.1 s4.1 fun v6 v7 => (extK_0 mLow wm4 b6 6 (len 6) v6, extK_0 mLow wm4 b7 7 (len 7) v7)))
    (hlo0 : lo0 = fLoS (mkPhaseLW0 s1 s2.2 s3.2 s4.2 s5 s67.1 s67.2))
    (hhi0 : hi0 = fHiS (mkPhaseLW0 s1 s2.2 s3.2 s4.2 s5 s67.1 s67.2))
    (hlo1 : lo1 = stepLo 0 lo0 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hhi1 : hi1 = stepHi 0 hi0 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hlo2 : lo2 = stepLo 1 lo1 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hhi2 : hi2 = stepHi 1 hi1 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hlo3 : lo3 = stepLo 2 lo2 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hhi3 : hi3 = stepHi 2 hi2 s2.2.wBase s3.2.wBase s4.2.wBase s5.wBase s67.1.wBase s67.2.wBase)
    (hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((x : ℕ) : ZMod M) ^ k =
      ∑ c ∈ range 2, (sgnF c : ZMod M) * (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)) :
    pPair M96 0 sgnF lo0 hi0 ∧ pPair M96 1 sgnF lo1 hi1 ∧ pPair M96 2 sgnF lo2 hi2 ∧ pPair M96 3 sgnF lo3 hi3 := by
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
  have hp2eq : s2.2 = extK_0 mW_ext mR4_S (bV 2) 2 (len 2) v2 := congrArg Prod.snd hs2
  rw [ht2eq] at hs3 hs4 hs5
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t2_3 ht2 hM3 _
  rw [he3, shl23_eq] at hs3
  have ht3eq : s3.1 = t3_5 := congrArg Prod.fst hs3
  have hp3eq : s3.2 = extK_0 mW_ext mR4_S (bV 3) 3 (len 3) v3 := congrArg Prod.snd hs3
  rw [ht3eq] at hs5 hs67
  obtain ⟨v4, t4_7, hc4, ht4, he4⟩ := step4_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t2_3 ht2 hM4 _
  rw [he4, shl23_eq] at hs4
  have ht4eq : s4.1 = t4_7 := congrArg Prod.fst hs4
  have hp4eq : s4.2 = extK_0 mW_ext mR4_S (bV 4) 4 (len 4) v4 := congrArg Prod.snd hs4
  rw [ht4eq] at hs67
  obtain ⟨v5, hc5, he5⟩ := step5_ex (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t2_3 t3_5 ht2 ht3 hM5 _
  rw [he5, shl23_eq] at hs5
  obtain ⟨v6, v7, hc6, hc7, he67⟩ := step67_ex_poly (Y := fun M => ZMod M) natOpsZ (fun M z => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGoodZ hM) x t3_5 t4_7 ht3 ht4 hM6 hM7
  rw [he67, ones_shiftRight (by decide : len 7 ≤ len 6), shl23_eq] at hs67
  have hp6eq : s67.1 = extK_0 mW_ext mR4_S (bV 6) 6 (len 6) v6 := congrArg Prod.fst hs67
  have hp7eq : s67.2 = extK_0 mW_ext mR4_S (bV 7) 7 (len 7) v7 := congrArg Prod.snd hs67
  have hzk : ∀ (k M z : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ((z : ℕ) : ZMod M) = ((x : ℕ) : ZMod M) ^ k → wOf sgnF k M z := fun k M z hk1 _hk7 hMk hz => by
    have hM : M ∣ 2 ^ (24 * len 2) := pow_dvd_pow_of_eq hMk (by interval_cases k <;> decide)
    dsimp only [wOf, sgC]; rw [hz, hpow k M hk1 hM]
    exact (eval_sum_cast G sgnF k hMk).trans (by apply Finset.sum_congr rfl; intro t _; congr 1; simp only [G, mkGroupSpec, Int.cast_sum, Int.cast_mul, Int.cast_natCast])
  exact finish_4phase_coord hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 sgnF hsgn
    (hzk 1 M1 v1 (by decide) (by decide) hM1 hc1) (hzk 2 M2 v2 (by decide) (by decide) hM2 hc2)
    (hzk 3 M3 v3 (by decide) (by decide) hM3 hc3) (hzk 4 M4 v4 (by decide) (by decide) hM4 hc4)
    (hzk 5 M5 v5 (by decide) (by decide) hM5 hc5) (hzk 6 M6 v6 (by decide) (by decide) hM6 hc6)
    (hzk 7 M7 v7 (by decide) (by decide) hM7 hc7)
    s1 s2.2 s3.2 s4.2 s5 s67.1 s67.2 lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3
    hs1 hp2eq hp3eq hp4eq hs5 hp6eq hp7eq hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 hlo3 hhi3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block0_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) :
    pPair M96 0 (sgn 0) b0Lo0.1 b0Hi0.1 ∧ pPair M96 1 (sgn 0) b0Lo1.1 b0Hi1.1 ∧ pPair M96 2 (sgn 0) b0Lo2.1 b0Hi2.1 ∧ pPair M96 3 (sgn 0) b0Lo3.1 b0Hi3.1 := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB0 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).1 := fun M _hM => by
    dsimp only [initB0, initB0Fn]; exact sumL_eq (hre_M M) (sgn 0) P0 _ (fl0 _)
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((initB0 : ℕ) : ZMod M) ^ k = ∑ c ∈ range 2, (sgn 0 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).1) (tf_k M k hk1)
    simp only [prod_fst_pow] at htf
    rw [← htf]; exact fl0 _
  exact blk_phase_sound_S hM96 (sgn 0) (SA 0) initB0 b0S1.1 b0S2.1 b0S3.1 b0S4.1 b0S5.1 b0S67.1 b0Lo0.1 b0Hi0.1 b0Lo1.1 b0Hi1.1 b0Lo2.1 b0Hi2.1 b0Lo3.1 b0Hi3.1 b0S1.2 b0S2.2 b0S3.2 b0S4.2 b0S5.2 b0S67.2 b0Lo0.2 b0Hi0.2 b0Lo1.2 b0Hi1.2 b0Lo2.2 b0Hi2.2 b0Lo3.2 b0Hi3.2 hpow
private theorem ppair_0_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 0 (sgn 0) b0Lo0.1 b0Hi0.1 := (block0_sound hM96).1
private theorem ppair_0_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 1 (sgn 0) b0Lo1.1 b0Hi1.1 := (block0_sound hM96).2.1
private theorem ppair_0_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 2 (sgn 0) b0Lo2.1 b0Hi2.1 := (block0_sound hM96).2.2.1
private theorem ppair_0_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 3 (sgn 0) b0Lo3.1 b0Hi3.1 := (block0_sound hM96).2.2.2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private abbrev block1_sound {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) :
    pPair M96 0 (sgn 1) b1Lo0.1 b1Hi0.1 ∧ pPair M96 1 (sgn 1) b1Lo1.1 b1Hi1.1 ∧ pPair M96 2 (sgn 1) b1Lo2.1 b1Hi2.1 ∧ pPair M96 3 (sgn 1) b1Lo3.1 b1Hi3.1 := by
  have hinit : ∀ (M : ℕ), M ∣ 2 ^ (24 * len 2) → ((initB1 : ℕ) : ZMod M) = ((tfQ (ZMod M)).fwd (R1 M)).2 := fun M hM => by
    dsimp only [initB1, initB1Fn]; exact sb_sumL_eq hM (hre_M M) (sgn 1) P1 N1 _ (fl1 _)
  have hpow : ∀ (k M : ℕ), 1 ≤ k → M ∣ 2 ^ (24 * len 2) → ((initB1 : ℕ) : ZMod M) ^ k = ∑ c ∈ range 2, (sgn 1 c : ZMod M) * RK M k c := fun k M hk1 hM => by
    rw [hinit M hM]
    have htf := congrArg (fun w => (w).2) (tf_k M k hk1)
    simp only [prod_snd_pow] at htf
    rw [← htf]; exact fl1 _
  exact blk_phase_sound_S hM96 (sgn 1) (SA 1) initB1 b1S1.1 b1S2.1 b1S3.1 b1S4.1 b1S5.1 b1S67.1 b1Lo0.1 b1Hi0.1 b1Lo1.1 b1Hi1.1 b1Lo2.1 b1Hi2.1 b1Lo3.1 b1Hi3.1 b1S1.2 b1S2.2 b1S3.2 b1S4.2 b1S5.2 b1S67.2 b1Lo0.2 b1Hi0.2 b1Lo1.2 b1Hi1.2 b1Lo2.2 b1Hi2.2 b1Lo3.2 b1Hi3.2 hpow
private theorem ppair_1_0 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 0 (sgn 1) b1Lo0.1 b1Hi0.1 := (block1_sound hM96).1
private theorem ppair_1_1 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 1 (sgn 1) b1Lo1.1 b1Hi1.1 := (block1_sound hM96).2.1
private theorem ppair_1_2 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 2 (sgn 1) b1Lo2.1 b1Hi2.1 := (block1_sound hM96).2.2.1
private theorem ppair_1_3 {M96 : ℕ} (hM96 : M96 = 2 ^ (96 * ndS)) : pPair M96 3 (sgn 1) b1Lo3.1 b1Hi3.1 := (block1_sound hM96).2.2.2

private theorem shortBox_abs_phase (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < ndS) (a : ℕ) :
    |((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (4 * (start + i) + r)| < (2 ^ 86 : ℤ) ∧
    |((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (4 * (start + i) + r)| < (2 ^ 86 : ℤ) := by
  have hphi : (4 : ℕ).totient = 2 := by decide
  rw [hphi]
  have hfit_all : (2 : ℤ) * (1089 * (((4 * (start + ndS) + 4) * (4 * (start + ndS) + 10) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by decide
  have hfit_i : (2 : ℤ) * (1089 * (((4 * (start + i) + r + 1) * (4 * (start + i) + r + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by
    have hm : (4 * (start + i) + r + 1) * (4 * (start + i) + r + 7) * capVal ≤ (4 * (start + ndS) + 4) * (4 * (start + ndS) + 10) * capVal :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hmz : (((4 * (start + i) + r + 1) * (4 * (start + i) + r + 7) * capVal : ℕ) : ℤ) ≤ (((4 * (start + ndS) + 4) * (4 * (start + ndS) + 10) * capVal : ℕ) : ℤ) := by exact_mod_cast hm
    linarith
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
      all_goals (simp only [len, start, ndS, origin] at hi ht ⊢; omega)
    exact scalar_cap m hm1 hm7 t hlt

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bound_q4 {a x : ℕ} (ha : a < 4) (hc : a.Coprime 4) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 4 a x - (x : ℝ) / ((4 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  suffices hfin : ∀ (M96 : ℕ), M96 = 2 ^ (96 * ndS) → |A27AIntegerNode.psi 4 a x - (x : ℝ) / ((4 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) from hfin _ rfl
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
      castOut (M96 := M96) pLo = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range ndS, ((shortLoGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) →
      castOut (M96 := M96) pHi = (tfQ (ZMod M96)).fwd (fun c => ∑ i ∈ range ndS, ((shortHiGen 4 B0 logBin (res c) (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) →
      md (96 * ndS) (Nat.add (invOutP pLo (dl a)) (ones 96 ndS * 2 ^ 86)) =
        packed 96 ndS (fun i => (((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) ∧
      md (96 * ndS) (Nat.add (invOutP pHi (dl a)) (ones 96 ndS * 2 ^ 86)) =
        packed 96 ndS (fun i => (((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) := by
    intro r pLo pHi hr hpLo hpHi
    obtain ⟨hc_lt, hres_eq⟩ := dl_spec_all a ha hc
    have hphi : (4 : ℕ).totient = 2 := by decide
    have habsP := fun i hi => shortBox_abs_phase r hr i hi a
    have hinvL : ((invOutP pLo (dl a) : ℕ) : ZMod M96) =
        ∑ i ∈ range ndS, ((((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
      rw [invOutP_cast hM96.dvd pLo (dl a) hc_lt, hpLo, (tfQ (ZMod M96)).inv_fwd _ (dl a) hc_lt]
      have hsz : (tfQ (ZMod M96)).size = 2 := rfl
      rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
    have hinvH : ((invOutP pHi (dl a) : ℕ) : ZMod M96) =
        ∑ i ∈ range ndS, ((((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (4 * (start + i) + r) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
      rw [invOutP_cast hM96.dvd pHi (dl a) hc_lt, hpHi, (tfQ (ZMod M96)).inv_fwd _ (dl a) hc_lt]
      have hsz : (tfQ (ZMod M96)).size = 2 := rfl
      rw [hsz, hres_eq, ← hphi, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
    exact ⟨unbias_M hM96 (fun i hi => (habsP i hi).1) hinvL, unbias_M hM96 (fun i hi => (habsP i hi).2) hinvH⟩
  have hwrap : ∀ (l0_0 l1_0 h0_0 h1_0 l0_1 l1_1 h0_1 h1_1 l0_2 l1_2 h0_2 h1_2 l0_3 l1_3 h0_3 h1_3 : ℕ),
      pPair M96 0 (sgn 0) l0_0 h0_0 → pPair M96 0 (sgn 1) l1_0 h1_0 →
      pPair M96 1 (sgn 0) l0_1 h0_1 → pPair M96 1 (sgn 1) l1_1 h1_1 →
      pPair M96 2 (sgn 0) l0_2 h0_2 → pPair M96 2 (sgn 1) l1_2 h1_2 →
      pPair M96 3 (sgn 0) l0_3 h0_3 → pPair M96 3 (sgn 1) l1_3 h1_3 →
      checkP0 bias86 loTab0 hiTab0 ⟨l0_2, l1_2⟩ ⟨h0_3, h1_3⟩ = true →
      checkP1 bias86 loTab1 hiTab1 ⟨l0_3, l1_3⟩ ⟨h0_0, h1_0⟩ = true →
      checkPTail bias86 loTab2 hiTab2 ⟨l0_0, l1_0⟩ ⟨h0_1, h1_1⟩ = true →
      checkPTail bias86 loTab3 hiTab3 ⟨l0_1, l1_1⟩ ⟨h0_2, h1_2⟩ = true →
      |A27AIntegerNode.psi 4 a x - (x : ℝ) / ((4 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
    intro l0_0 l1_0 h0_0 h1_0 l0_1 l1_1 h0_1 h1_1 l0_2 l1_2 h0_2 h1_2 l0_3 l1_3 h0_3 h1_3
      p0_0 p1_0 p0_1 p1_1 p0_2 p1_2 p0_3 p1_3 hchk0 hchk1 hchk2 hchk3
    unfold checkP0 at hchk0; unfold checkP1 at hchk1; unfold checkPTail at hchk2 hchk3
    obtain ⟨hc_lt, _⟩ := dl_spec_all a ha hc
    set c := dl a
    have ha0 := (allRange_eq 6 2 0 _ (by decide)).mp hchk0 c hc_lt
    have ha1 := (allRange_eq 6 2 0 _ (by decide)).mp hchk1 c hc_lt
    have ha2 := (allRange_eq 6 2 0 _ (by decide)).mp hchk2 c hc_lt
    have ha3 := (allRange_eq 6 2 0 _ (by decide)).mp hchk3 c hc_lt
    rw [Nat.zero_add] at ha0 ha1 ha2 ha3
    simp only [Bool.and_eq_true] at ha0 ha1 ha2 ha3
    obtain ⟨hL0, hH0⟩ := ha0; obtain ⟨hL1, hH1⟩ := ha1; obtain ⟨hL2, hH2⟩ := ha2; obtain ⟨hL3, hH3⟩ := ha3
    rw [hbias_def] at hL0 hH0 hL1 hH1 hL2 hH2 hL3 hH3
    have hsh0 := (fun a0 a1 => hinv_phase 0 ⟨l0_0, l1_0⟩ ⟨h0_0, h1_0⟩ (by decide) (Prod.ext ((a0.1.trans (fl0 _).symm)) ((a1.1.trans (fl1 _).symm))) (Prod.ext ((a0.2.trans (fl0 _).symm)) ((a1.2.trans (fl1 _).symm)))) p0_0 p1_0
    have hsh1 := (fun a0 a1 => hinv_phase 1 ⟨l0_1, l1_1⟩ ⟨h0_1, h1_1⟩ (by decide) (Prod.ext ((a0.1.trans (fl0 _).symm)) ((a1.1.trans (fl1 _).symm))) (Prod.ext ((a0.2.trans (fl0 _).symm)) ((a1.2.trans (fl1 _).symm)))) p0_1 p1_1
    have hsh2 := (fun a0 a1 => hinv_phase 2 ⟨l0_2, l1_2⟩ ⟨h0_2, h1_2⟩ (by decide) (Prod.ext ((a0.1.trans (fl0 _).symm)) ((a1.1.trans (fl1 _).symm))) (Prod.ext ((a0.2.trans (fl0 _).symm)) ((a1.2.trans (fl1 _).symm)))) p0_2 p1_2
    have hsh3 := (fun a0 a1 => hinv_phase 3 ⟨l0_3, l1_3⟩ ⟨h0_3, h1_3⟩ (by decide) (Prod.ext ((a0.1.trans (fl0 _).symm)) ((a1.1.trans (fl1 _).symm))) (Prod.ext ((a0.2.trans (fl0 _).symm)) ((a1.2.trans (fl1 _).symm)))) p0_3 p1_3
    have hlin := linSpec_q4
    have hfitL : ∀ b < S1_nBlks, S1_blkFitS loLineW_q4 b = true := hlin.1
    have hfitH : ∀ b < S1_nBlks, S1_blkFitS hiLineW_q4 b = true := hlin.2.1
    have hlo0_eq : loTab0 = packed 96 ndS (fun m => S1_linAtS loLineW_q4 lastLoV_q4 (4 * m + 0)) := by rw [hlo0_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi0_eq : hiTab0 = packed 96 ndS (fun m => S1_linAtS hiLineW_q4 lastHiV_q4 (4 * m + 0)) := by rw [hhi0_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hlo1_eq : loTab1 = packed 96 (ndS - 1) (fun m => S1_linAtS loLineW_q4 lastLoV_q4 (4 * m + 1)) := by rw [hlo1_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi1_eq : hiTab1 = packed 96 (ndS - 1) (fun m => S1_linAtS hiLineW_q4 lastHiV_q4 (4 * m + 1)) := by rw [hhi1_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hlo2_eq : loTab2 = packed 96 (ndS - 1) (fun m => S1_linAtS loLineW_q4 lastLoV_q4 (4 * m + 2)) := by rw [hlo2_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi2_eq : hiTab2 = packed 96 (ndS - 1) (fun m => S1_linAtS hiLineW_q4 lastHiV_q4 (4 * m + 2)) := by rw [hhi2_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hlo3_eq : loTab3 = packed 96 (ndS - 1) (fun m => S1_linAtS loLineW_q4 lastLoV_q4 (4 * m + 3)) := by rw [hlo3_def, S1_buildLinTabPhase_eq (by decide) hfitL]; rfl
    have hhi3_eq : hiTab3 = packed 96 (ndS - 1) (fun m => S1_linAtS hiLineW_q4 lastHiV_q4 (4 * m + 3)) := by rw [hhi3_def, S1_buildLinTabPhase_eq (by decide) hfitH]; rfl
    have hfitP : ∀ r < 4,
        Fits 96 ndS (fun i => (((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) ∧
        Fits 96 ndS (fun i => (((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat) := fun r hr =>
      ⟨fun i hi => by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).1; dsimp only; omega,
       fun i hi => by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).2; dsimp only; omega⟩
    have hhalfP : ∀ r < 4, ∀ i < ndS,
        (((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat < A27ACompare.half ∧
        (((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (4 * (start + i) + r) + (2 ^ 86 : ℤ)).toNat < A27ACompare.half := fun r hr i hi =>
      ⟨by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).1; change _ < 2 ^ 95; omega,
       by have := abs_lt.mp (shortBox_abs_phase r hr i hi a).2; change _ < 2 ^ 95; omega⟩
    rw [hlo0_eq, hsh2.1] at hL0
    rw [hhi0_eq, hsh3.2] at hH0
    rw [hlo1_eq, hsh3.1, packed_trunc_96 (by decide : 1 ≤ ndS) _ (hfitP 3 (by decide)).1] at hL1
    rw [hhi1_eq, hsh0.2, packed_tail_96 (by decide : 1 ≤ ndS) _ (hfitP 0 (by decide)).2] at hH1
    rw [hlo2_eq, hsh0.1, packed_tail_96 (by decide : 1 ≤ ndS) _ (hfitP 0 (by decide)).1] at hL2
    rw [hhi2_eq, hsh1.2, packed_tail_96 (by decide : 1 ≤ ndS) _ (hfitP 1 (by decide)).2] at hH2
    rw [hlo3_eq, hsh1.1, packed_tail_96 (by decide : 1 ≤ ndS) _ (hfitP 1 (by decide)).1] at hL3
    rw [hhi3_eq, hsh2.2, packed_tail_96 (by decide : 1 ≤ ndS) _ (hfitP 2 (by decide)).2] at hH3
    have hLoPt : ∀ k < nodes1 - 1, S1_linAtS loLineW_q4 lastLoV_q4 k ≤ (((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (start1 + k) + (2 ^ 86 : ℤ)).toNat := by
      intro k hk; set m := k / 4; set r0 := k % 4
      have hkr : k = 4 * m + r0 := by omega
      have hr0_lt : r0 < 4 := Nat.mod_lt k (by decide)
      interval_cases r0
      · have hm : m < ndS := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 0) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 2 (by decide) j hj).1) hL0 hm
        rw [show 4 * m + 0 = k by omega, show 4 * (start + m) + 2 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 1) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 3 (by decide) j (by omega)).1) hL1 hm
        rw [show 4 * m + 1 = k by omega, show 4 * (start + m) + 3 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 2) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 0 (by decide) (j + 1) (by omega)).1) hL2 hm
        rw [show 4 * m + 2 = k by omega, show 4 * (start + (m + 1)) + 0 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => hlin.2.2.1 (4 * j + 3) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) (fun j hj => (hhalfP 1 (by decide) (j + 1) (by omega)).1) hL3 hm
        rw [show 4 * m + 3 = k by omega, show 4 * (start + (m + 1)) + 1 = start1 + k by dsimp only [start, start1]; omega] at h1; exact h1
    have hHiPt : ∀ k < nodes1 - 1, (((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (start1 + (k + 1)) + (2 ^ 86 : ℤ)).toNat ≤ S1_linAtS hiLineW_q4 lastHiV_q4 k := by
      intro k hk; set m := k / 4; set r0 := k % 4
      have hkr : k = 4 * m + r0 := by omega
      have hr0_lt : r0 < 4 := Nat.mod_lt k (by decide)
      interval_cases r0
      · have hm : m < ndS := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 3 (by decide) j hj).2) (fun j hj => hlin.2.2.2.1 (4 * j + 0) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) hH0 hm
        rw [show 4 * m + 0 = k by omega, show 4 * (start + m) + 3 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 0 (by decide) (j + 1) (by omega)).2) (fun j hj => hlin.2.2.2.1 (4 * j + 1) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) hH1 hm
        rw [show 4 * m + 1 = k by omega, show 4 * (start + (m + 1)) + 0 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 1 (by decide) (j + 1) (by omega)).2) (fun j hj => hlin.2.2.2.1 (4 * j + 2) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) hH2 hm
        rw [show 4 * m + 2 = k by omega, show 4 * (start + (m + 1)) + 1 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
      · have hm : m < ndS - 1 := by dsimp only [ndS, nodes1] at hk ⊢; omega
        have h1 := A27ACompare.of_allLe (fun j hj => (hhalfP 2 (by decide) (j + 1) (by omega)).2) (fun j hj => hlin.2.2.2.1 (4 * j + 3) (by dsimp only [ndS, nodes1] at hj ⊢; omega)) hH3 hm
        rw [show 4 * m + 3 = k by omega, show 4 * (start + (m + 1)) + 2 = start1 + (k + 1) by dsimp only [start, start1]; omega] at h1; exact h1
    have habs : ∀ k < nodes1, |((4 : ℕ).totient : ℤ) * shortLoGen 4 B0 logBin a (start1 + k)| < (2 ^ 86 : ℤ) ∧
        |((4 : ℕ).totient : ℤ) * shortHiGen 4 B0 logBin a (start1 + k)| < (2 ^ 86 : ℤ) := fun k hk =>
      shortBox1_abs_q 4 2 (by decide) (by decide) k hk a
    have hsound : ∀ k < nodes1, A27AScale17Boxes.Contains
        (boxWith 8 1 4 22 5 (start1 + k) (allNonzeroDivs B0 (nodeX1 k)).card (sumLogDivs (allNonzeroDivs B0 (nodeX1 k)))
          (shortLoGen 4 B0 logBin a (start1 + k)) (shortHiGen 4 B0 logBin a (start1 + k)) (center B0 (nodeX1 k)))
        ((den 8 4 : ℝ) * A27AIntegerNode.psi 4 a (nodeX1 k)) := fun k hk => by
      have hs := sound20 (q := 4) (E := 22) (E0 := 5) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX1_ge_3 hk) (nodeX1_lt_29_8 hk)
      dsimp only at hs
      rw [logBin_nodeX1 hk, (shortBox20_eq 4 B0 a _).1, (shortBox20_eq 4 B0 a _).2] at hs
      exact hs
    exact interval_of_pointwise_bound (s := 8) (shMul := 1) (q := 4) (E := 22) (E0 := 5) (a := a) (nd := nodes1)
      (xNode := nodeX1) (jNode := fun k => start1 + k)
      (nzNode := fun k => (allNonzeroDivs B0 (nodeX1 k)).card)
      (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX1 k)))
      (cNode := fun k => center B0 (nodeX1 k))
      (by decide) (by decide) (by decide) (by decide) nodeX1_0_le nodeX1_last_ge hsound habs
      hlin.2.2.2.2.1 hlin.2.2.2.2.2 hLoPt hHiPt hx10 hx11
  exact hwrap b0Lo0.1 b1Lo0.1 b0Hi0.1 b1Hi0.1 b0Lo1.1 b1Lo1.1 b0Hi1.1 b1Hi1.1 b0Lo2.1 b1Lo2.1 b0Hi2.1 b1Hi2.1 b0Lo3.1 b1Lo3.1 b0Hi3.1 b1Hi3.1 (ppair_0_0 hM96) (ppair_1_0 hM96) (ppair_0_1 hM96) (ppair_1_1 hM96) (ppair_0_2 hM96) (ppair_1_2 hM96) (ppair_0_3 hM96) (ppair_1_3 hM96) hv0 hv1 hv2 hv3

end Q4

theorem bound_q4 {a x : ℕ} (ha : a < 4) (hc : a.Coprime 4) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |A27AIntegerNode.psi 4 a x - (x : ℝ) / ((4 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) :=
  Q4.bound_q4 ha hc hx10 hx11

end
end A27AMod04
