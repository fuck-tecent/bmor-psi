import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.RegTable

noncomputable section

namespace ReqVecs64
open Finset B6f45 B6f45.Edges B6f45.Words B6f45.ShiftPack B6f45.Tiles B6f45.TilesChecked B6f45.ScanData B6f45.LogShort B6f45.Long B6f45.Center B6f45.RegTable B6f45.CoarseShort B6f45.Grid
open AnalyticTail64 ScanData64 Center64 NodeBase64 RegTable64
open scoped ArithmeticFunction.Moebius
def K3_64 (q:ℕ):ℕ :=
  match q with
  | 17 => 136042
  | 19 => 136307
  | 21 => 133996
  | 23 => 136735
  | 25 => 135969
  | 27 => 136042
  | 29 => 137202
  | 31 => 137317
  | 32 => 136876
  | 33 => 135179
  | 35 => 135078
  | 36 => 135279
  | 37 => 137637
  | 39 => 135577
  | 40 => 135577
  | 41 => 137818
  | 43 => 137908
  | 44 => 136235
  | 45 => 135254
  | 47 => 138043
  | 48 => 135847
  | 49 => 137202
  | 51 => 136187
  | 52 => 136617
  | 53 => 138243
  | 55 => 136091
  | 56 => 136355
  | 57 => 136427
  | 59 => 138398
  | 60 => 134517
  | 61 => 138464
  | 63 => 135994
  | 64 => 137976
  | 65 => 136451
  | 67 => 138595
  | 68 => 137179
  | 69 => 136806
  | 71 => 138682
  | 72 => 136546
  | 73 => 138704
  | 75 => 136115
  | 76 => 137386
  | 77 => 136759
  | 79 => 138813
  | 80 => 136759
  | 81 => 137728
  | 83 => 138877
  | 84 => 135329
  | 85 => 136970
  | 87 => 137225
  | 88 => 137317
  | 89 => 138985
  | 91 => 137063
  | 92 => 137751
  | 93 => 137340
  | 95 => 137179
  | 96 => 136993
  | 97 => 139092
  | 99 => 136923
  | 100 => 137086
  | 101 => 139135
  | 103 => 139157
  | 104 => 137637
  | 105 => 135204
  | _ => zD_64
def Kt_64 (q:ℕ):ℕ :=
  match q with
  | 17 => 68021
  | 19 => 68154
  | 21 => 66998
  | 23 => 68368
  | 25 => 67985
  | 27 => 68021
  | 29 => 68601
  | 31 => 68659
  | 32 => 68438
  | 33 => 67590
  | 35 => 67539
  | 36 => 67640
  | 37 => 68819
  | 39 => 67789
  | 40 => 67789
  | 41 => 68909
  | 43 => 68954
  | 44 => 68118
  | 45 => 67627
  | 47 => 69022
  | 48 => 67924
  | 49 => 68601
  | 51 => 68094
  | 52 => 68309
  | 53 => 69122
  | 55 => 68046
  | 56 => 68178
  | 57 => 68214
  | 59 => 69199
  | 60 => 67259
  | 61 => 69232
  | 63 => 67997
  | 64 => 68988
  | 65 => 68226
  | 67 => 69298
  | 68 => 68590
  | 69 => 68403
  | 71 => 69341
  | 72 => 68273
  | 73 => 69352
  | 75 => 68058
  | 76 => 68693
  | 77 => 68380
  | 79 => 69407
  | 80 => 68380
  | 81 => 68864
  | 83 => 69439
  | 84 => 67665
  | 85 => 68485
  | 87 => 68613
  | 88 => 68659
  | 89 => 69493
  | 91 => 68532
  | 92 => 68876
  | 93 => 68670
  | 95 => 68590
  | 96 => 68497
  | 97 => 69546
  | 99 => 68462
  | 100 => 68543
  | 101 => 69568
  | 103 => 69579
  | 104 => 68819
  | 105 => 67602
  | _ => zP_64

theorem zbb64 {q:ℕ} (hq:EffMod64 q) :
    0 < K3_64 q ∧ K3_64 q ≤ zD_64 ∧ Xcut64 q ≤ B6f45.Tiles.edge (J0_64 + 2*K3_64 q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, ?_⟩
    rw [← edgeFast_eq]; decide +kernel

theorem ES64 {q:ℕ} (hq:EffMod64 q) :
    0 < Kt_64 q ∧ Kt_64 q ≤ zP_64 ∧ Xcut64 q ≤ B6f45.Tiles.edge (J0_64 + 4*Kt_64 q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, ?_⟩
    rw [← edgeFast_eq]; decide +kernel

noncomputable def IC64 (v:ℕ):ℕ := VB 96 zD_64 v
noncomputable def IA64 (v:ℕ):ℕ := Nat.shiftRight v 96
noncomputable def ID64 (v:ℕ):ℕ := VB 96 zP_64 v
noncomputable def IB64 (v:ℕ):ℕ := Nat.shiftRight v 96

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zeE64:{v:ℕ // v = Yj 17 192 96} := ⟨_,rfl⟩
noncomputable def JB64 (v:ℕ):ℕ := VS 17 192 96 (Nat.land v zeE64.val)

theorem zaQ64 (f:ℕ → ℕ) (hf:∀ i < zU_64, f i < 2^96) :
    IC64 (word (2^96) zU_64 f) = word (2^96) zD_64 f := by
  unfold IC64; rw [IE (by decide) (by decide +kernel:zD_64 ≤ zU_64) f hf, ← Z9 (by decide +kernel:zD_64 ≤ zU_64) f]

theorem zaN64 (f:ℕ → ℕ) (hf:∀ i < zU_64, f i < 2^96) :
    IA64 (word (2^96) zU_64 f) = word (2^96) zD_64 (fun i => f (i+1)) := by
  unfold IA64
  have h1 := (za9_64 (w:=96) (nL:=1) (nR:=zD_64) (by decide) f (by simpa [zU_64,zD_64] using hf)).1
  simpa [zU_64,zD_64,Nat.add_comm 1] using h1

theorem zaP64 (f:ℕ → ℕ) (hf:∀ i < VA_64, f i < 2^96) :
    ID64 (word (2^96) VA_64 f) = word (2^96) zP_64 f := by
  unfold ID64; rw [IE (by decide) (by decide +kernel:zP_64 ≤ VA_64) f hf, ← Z9 (by decide +kernel:zP_64 ≤ VA_64) f]

theorem zaM64 (f:ℕ → ℕ) (hf:∀ i < VA_64, f i < 2^96) :
    IB64 (word (2^96) VA_64 f) = word (2^96) zP_64 (fun i => f (i+1)) := by
  unfold IB64
  have h1 := (za9_64 (w:=96) (nL:=1) (nR:=zP_64) (by decide) f (by simpa [VA_64,zP_64] using hf)).1
  simpa [VA_64,zP_64,Nat.add_comm 1] using h1

theorem IY64 (f:ℕ → ℕ) (hf:∀ i < zU_64, f i < 2^96) :
    JB64 (word (2^96) zU_64 f) = word (2^96) VA_64 (fun k => f (2*k)) := by
  unfold JB64
  let fx:ℕ → ℕ := fun i => if i < zU_64 then f i else 0
  have hfx:∀ i < 2^18, fx i < 2^96 := fun i _ => by
    dsimp [fx]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos 96
  have hpad:word (2^96) zU_64 f = word (2^96) (2^18) fx := Z9 (by decide +kernel:zU_64 ≤ 2^18) f
  have hgrp:word (2^96) (2^18) fx = word (2^192) (2^17) (fun k => fx (2*k) + fx (2*k+1)*2^96) := by
    have h1 := word_pair_group 96 (2^17) fx
    simpa only [show 2*96 = 192 by decide,show 2*2^17 = 2^18 by decide] using h1
  have hfg:∀ k < 2^17, fx (2*k) + fx (2*k+1)*2^96 < 2^192 := fun k hk => by
    have h0 := hfx (2*k) (by omega); have h1 := hfx (2*k+1) (by omega)
    have hp:2^192 = 2^96*2^96 := by rw [← pow_add]
    rw [hp]; nlinarith
  have VP:Nat.land (word (2^192) (2^17) (fun k => fx (2*k) + fx (2*k+1)*2^96)) zeE64.val =
      word (2^192) (2^17) (fun k => fx (2*k)) := by
    rw [Qy,zeE64.property,Kz]
    have h1 := VT (w:=192) (n:=2^17) (s:=0) (k:=96) (by decide) (by decide) _ hfg
    simp only [Nat.shiftRight_zero] at h1
    rw [h1]
    apply sum_congr rfl; intro k hk
    have hlt := mem_range.mp hk
    have h0 := hfx (2*k) (by omega)
    dsimp only
    rw [Nat.mul_comm (fx (2*k+1)),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  rw [hpad,hgrp,VP,Pd 17 192 96 (by decide) (by decide) _ (fun k hk => hfx (2*k) (by omega))]
  have zbX:word (2^96) (2^17) (fun k => fx (2*k)) =
      word (2^96) (2^17) (fun k => if k < VA_64 then f (2*k) else 0) := by
    apply zT; intro k _
    dsimp only [fx,zU_64,VA_64]
    by_cases h:k < 69824
    · rw [if_pos (by omega),if_pos h]
    · rw [if_neg (by omega),if_neg h]
  rw [zbX]
  exact (Z9 (by decide +kernel:VA_64 ≤ 2^17) (fun k => f (2*k))).symm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def KI64:{v:ℕ // v = zm 96 zD_64} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def EV64:{v:ℕ // v = Nat.mul KI64.val (Nat.shiftLeft 1 95)} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Kr64:{v:ℕ // v = zm 96 zP_64} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def F1_64:{v:ℕ // v = Nat.mul Kr64.val (Nat.shiftLeft 1 95)} := ⟨_,rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def US64:{v:ℕ // v = IC64 Kw64.val} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Jv64:{v:ℕ // v = IC64 zcO64.val} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zcQ64:{v:ℕ // v = IA64 zbg64} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zcX64:{v:ℕ // v = IA64 zbi64} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Jw64:{v:ℕ // v = IA64 K8_64.val} := ⟨_,rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zc3_64:{v:ℕ // v = JB64 Kw64.val} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Q5_64:{v:ℕ // v = ID64 zc3_64.val} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Yk64:{v:ℕ // v = ID64 (JB64 zcO64.val)} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zcR64:{v:ℕ // v = IB64 (JB64 zbg64)} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zc0_64:{v:ℕ // v = IB64 (JB64 zbi64)} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Yl64:{v:ℕ // v = IB64 (JB64 K8_64.val)} := ⟨_,rfl⟩

noncomputable def zdP64 (N J2 stopN q xL budL gHiU nzJU jU1:ℕ):ℕ :=
  let sS := zQ64 q; let sX := KK64 q; let sG := VW64 q
  let Dq := Y6_64 q; let oG := VK64 q
  let pos := Nat.add
    (Nat.mul J2 (Nat.add (Nat.add Zm (Nat.mul sS Yc)) (Nat.mul sG oG)))
    (Nat.add (Nat.mul xL (Nat.mul Q3 sX)) (Nat.mul budL sS))
  let neg := Nat.add (Nat.mul gHiU sG)
    (Nat.add (Nat.mul nzJU (Nat.mul (Nat.mul 420 sS) Dq))
      (Nat.mul jU1 (Nat.mul (Nat.mul 420 sS) 11)))
  zfB 96 N stopN (Nat.sub (Nat.shiftLeft 1 95) 1) (Nat.sub pos neg)

noncomputable def PA64 (q xL budL gHiU nzJU jU1:ℕ):ℕ :=
  zdP64 zD_64 KI64.val (K3_64 q) q xL budL gHiU nzJU jU1

noncomputable def Vf64 (q xL budL gHiU nzJU jU1:ℕ):ℕ :=
  zdP64 zP_64 Kr64.val (Kt_64 q) q xL budL gHiU nzJU jU1

noncomputable def UA64 (q:ℕ):ℕ := if JQ64 q then Nat.add zcQ64.val (IA64 (K6_64 q)) else zcQ64.val
noncomputable def UI64 (q:ℕ):ℕ := if JQ64 q then Nat.sub zcX64.val (IA64 (J5_64 q)) else zcX64.val
noncomputable def QT64 (q:ℕ):ℕ := if JQ64 q then Nat.add zcR64.val (IB64 (JB64 (K6_64 q))) else zcR64.val
noncomputable def QW64 (q:ℕ):ℕ := if JQ64 q then Nat.sub zc0_64.val (IB64 (JB64 (J5_64 q))) else zc0_64.val

theorem zjy64 {N J2 stopN q:ℕ} (hq:EffMod64 q)
    (honesW:J2 = zm 96 N) (Zu:stopN ≤ N)
    {fxL fBud fGHi fNzU fJU1:ℕ → ℕ}
    {xL budL gHiU nzJU jU1:ℕ}
    (hxL:xL = word (2^96) N fxL) (hbud:budL = word (2^96) N fBud)
    (hgHi:gHiU = word (2^96) N fGHi) (hnzU:nzJU = word (2^96) N fNzU) (hjU:jU1 = word (2^96) N fJU1)
    (hlim:∀ i < N, fxL i < 2^48 ∧ fBud i < 2^64 ∧ fGHi i < 2^70 ∧ fNzU i < 2^38 ∧ fJU1 i < 2^22) :
    let sS := zQ64 q; let sX := KK64 q; let sG := VW64 q; let Dq := Y6_64 q; let oG := VK64 q
    let hiFn := fun i => if i < stopN then
      (Zm + sS*Yc + sG*oG + Q3*sX*fxL i + sS*fBud i) -
      (sG*fGHi i + 420*sS*Dq*fNzU i + 420*11*sS*fJU1 i) else 2^95 - 1
    zdP64 N J2 stopN q xL budL gHiU nzJU jU1 = word (2^96) N hiFn ∧
    (∀ i < N, hiFn i < 2^95) ∧
    (∀ i < N, sG*fGHi i + 420*sS*Dq*fNzU i + 420*11*sS*fJU1 i ≤ Zm + sS*Yc + sG*oG + Q3*sX*fxL i + sS*fBud i) := by
  intro sS sX sG Dq oG hiFn
  have hqB:sS ≤ 10506 ∧ sX ≤ 103 ∧ sG ≤ 102 ∧ Dq ≤ 400 ∧ oG ≤ QJ + Vc := by
    dsimp [sS,sX,sG,Dq,oG]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  obtain ⟨hsS,hsX,hsG,hDq,hoG⟩ := hqB
  have hnb:∀ i < N, sG*fGHi i + 420*sS*Dq*fNzU i + 420*11*sS*fJU1 i ≤ Zm + sS*Yc + sG*oG + Q3*sX*fxL i + sS*fBud i := by
    intro i hi
    obtain ⟨_,_,hGH,hNU,hJ⟩ := hlim i hi
    have h3:sG*fGHi i < 103*2^70 := Nat.mul_lt_mul'' (by omega) hGH
    have h4:420*sS*Dq*fNzU i < 420*10507*401*2^38 :=
      Nat.mul_lt_mul'' (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 420 hsS) hDq) (by decide +kernel)) hNU
    have h5:420*11*sS*fJU1 i < 420*11*10507*2^22 :=
      Nat.mul_lt_mul'' (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (420*11) hsS) (by decide +kernel)) hJ
    have hcap2:103*2^70 + 420*10507*401*2^38 + 420*11*10507*2^22 ≤ Zm := by decide +kernel
    exact ((Nat.add_le_add (Nat.add_le_add h3.le h4.le) h5.le).trans hcap2).trans (by omega)
  have hfit95:∀ i < N, (Zm + sS*Yc + sG*oG + Q3*sX*fxL i + sS*fBud i) < 2^95 := by
    intro i hi
    obtain ⟨hXL,hB,_,_,_⟩ := hlim i hi
    have hc1:sS*Yc ≤ 10506*Yc := Nat.mul_le_mul_right _ hsS
    have hc2:sG*oG ≤ 102*(QJ+Vc) := Nat.mul_le_mul hsG hoG
    have hc4:Q3*sX*fxL i < Q3*104*2^48 :=
      Nat.mul_lt_mul'' (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsX) (by decide +kernel)) hXL
    have hc7:sS*fBud i < 10507*2^64 := Nat.mul_lt_mul'' (by omega) hB
    have hcap4:Zm + 10506*Yc + 102*(QJ+Vc) + Q3*104*2^48 + 10507*2^64 < 2^95 := by decide +kernel
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hc1) hc2) hc4.le) hc7.le) hcap4
  have Ug:J2 = word (2^96) N (fun _ => 1) := honesW.trans (QG 96 N (by decide))
  have I4:2^95 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  refine ⟨?_,?_,hnb⟩
  · unfold zdP64; simp only [Zg,ZN,Zh,ZP,Nat.one_shiftLeft]
    have Qo:J2*(Zm+sS*Yc+sG*oG) + (xL*(Q3*sX) + budL*sS) =
        word (2^96) N (fun i => Zm + sS*Yc + sG*oG + Q3*sX*fxL i + sS*fBud i) := by
      have hc0 := (congrArg (· * (Zm+sS*Yc+sG*oG)) Ug).trans (ZQ _ _ _ _)
      have hc1 := (congrArg (· * (Q3*sX)) hxL).trans (ZQ _ _ _ _)
      have hc2 := (congrArg (· * sS) hbud).trans (ZQ _ _ _ _)
      have h12 := (congrArg₂ (· + ·) hc1 hc2).trans (Z2 _ _ _ _)
      refine ((congrArg₂ (· + ·) hc0 h12).trans (Z2 _ _ _ _)).trans ?_
      apply sum_congr rfl; intro i _; dsimp only; refine congrArg (· * (2^96)^i) ?_; ring
    have hneg:gHiU*sG + (nzJU*(420*sS*Dq) + jU1*(420*sS*11)) =
        word (2^96) N (fun i => sG*fGHi i + 420*sS*Dq*fNzU i + 420*11*sS*fJU1 i) := by
      have hc1 := (congrArg (· * sG) hgHi).trans (ZQ _ _ _ _)
      have hc2 := (congrArg (· * (420*sS*Dq)) hnzU).trans (ZQ _ _ _ _)
      have hc3 := (congrArg (· * (420*sS*11)) hjU).trans (ZQ _ _ _ _)
      have h23 := (congrArg₂ (· + ·) hc2 hc3).trans (Z2 _ _ _ _)
      refine ((congrArg₂ (· + ·) hc1 h23).trans (Z2 _ _ _ _)).trans ?_
      apply sum_congr rfl; intro i _; dsimp only; refine congrArg (· * (2^96)^i) ?_; ring
    rw [Qo,hneg,J4 _ _ _ _ (fun i hi => hnb i hi),
      zq3 (by decide:0 < 96) Zu _ (fun i hi => lt_of_le_of_lt (Nat.sub_le _ _) ((hfit95 i hi).trans I4))]
  · intro i hi; dsimp [hiFn]; split_ifs
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (hfit95 i hi)
    · exact Nat.sub_lt (Nat.two_pow_pos 95) (by decide:0 < 1)

theorem znu64 {q:ℕ} (hq:EffMod64 q) :
    ∃ (fGHi fNzU:ℕ → ℕ),
      UA64 q = word (2^96) zD_64 fGHi ∧ UI64 q = word (2^96) zD_64 fNzU ∧
      (∀ i < zD_64, fGHi i < 2^70 ∧ fNzU i < 2^38) ∧
      (∀ i < zD_64,
        let jU := J0_64 + 2*(i+1)
        fNzU i = (JI q B (B6f45.Tiles.edge jU)).card*(jU+1) ∧
        (420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B (B6f45.Tiles.edge jU),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge jU) d ≤
          (fGHi i:ℝ) - VK64 q) := by
  obtain ⟨_,_,_,_,_,ze6,zfg⟩ := effMod64_props hq
  obtain ⟨eHi,eNz,heHi,heNz,heFit,heBd⟩ := zhx64
  have KD:2^69 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have Pm:2^37 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zbF:2^69 < 2^70 := Nat.pow_lt_pow_right (by decide) (by decide)
  have I3:2^37 < 2^38 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zbL:zcQ64.val = word (2^96) zD_64 (fun i => eHi (i+1)) :=
    zcQ64.property.trans (by rw [heHi]; exact zaN64 eHi (fun i hi => (heFit i hi).1.trans KD))
  have zbQ:zcX64.val = word (2^96) zD_64 (fun i => eNz (i+1)) :=
    zcX64.property.trans (by rw [heNz]; exact zaN64 eNz (fun i hi => (heFit i hi).2.trans Pm))
  by_cases hex:JQ64 q = true
  · have hqPr:q.Prime := ze6 hex
    obtain ⟨dHi,dNz,hdHi,hdNz,hdFit,hdBd⟩ := zgN64 hex
    have ze1:IA64 (K6_64 q) = word (2^96) zD_64 (fun i => dHi (i+1)) := by
      rw [hdHi]; exact zaN64 dHi (fun i hi => (hdFit i hi).1.trans KD)
    have ze4:IA64 (J5_64 q) = word (2^96) zD_64 (fun i => dNz (i+1)) := by
      rw [hdNz]; exact zaN64 dNz (fun i hi => (hdFit i hi).2.trans Pm)
    have hnz_le:∀ i < zU_64, dNz i ≤ eNz i := fun i hi => by
      rw [(heBd i hi).1,(hdBd i hi).1]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
    refine ⟨fun i => eHi (i+1) + dHi (i+1), fun i => eNz (i+1) - dNz (i+1), ?_, ?_, ?_, ?_⟩
    · simp only [UA64,hex,↓reduceIte,Zg]; rw [zbL,ze1,Z2]
    · simp only [UI64,hex,↓reduceIte,ZN]
      rw [zbQ,ze4,J4 _ _ _ _ (fun i hi => hnz_le (i+1) (by dsimp only [zU_64,zD_64] at *; omega))]
    · intro i hi
      have h2 := heFit (i+1) (by dsimp only [zU_64,zD_64] at *; omega)
      have h4 := hdFit (i+1) (by dsimp only [zU_64,zD_64] at *; omega)
      have h69_add:2^69 + 2^69 = 2^70 := by rw [← Nat.two_mul,← pow_succ']
      exact ⟨(Nat.add_lt_add h2.1 h4.1).trans_le h69_add.le, lt_of_le_of_lt (Nat.sub_le _ _) (h2.2.trans I3)⟩
    · intro i hi
      obtain ⟨hu,hdisj⟩ := zgO (B:=B) (x:=B6f45.Tiles.edge (J0_64+2*(i+1))) hqPr
      have hsum_sp :
          (∑ d ∈ VO B (B6f45.Tiles.edge (J0_64+2*(i+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+2*(i+1))) d) =
            (∑ d ∈ Vu q B (B6f45.Tiles.edge (J0_64+2*(i+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+2*(i+1))) d) +
            (∑ d ∈ KB q B (B6f45.Tiles.edge (J0_64+2*(i+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+2*(i+1))) d) := by
        rw [hu,Finset.sum_union hdisj]
      have hcard_sp:Jh (VO B (B6f45.Tiles.edge (J0_64+2*(i+1)))) =
          (JI q B (B6f45.Tiles.edge (J0_64+2*(i+1)))).card + Jh (KB q B (B6f45.Tiles.edge (J0_64+2*(i+1)))) := by
        unfold Jh JI; rw [hu,Finset.filter_union,Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have heU := heBd (i+1) (by dsimp only [zU_64,zD_64] at *; omega)
      have hdU := hdBd (i+1) (by dsimp only [zU_64,zD_64] at *; omega)
      have hoG:(VK64 q:ℝ) = (QJ:ℝ) + (Vc:ℝ) := by simp [VK64,hex]
      have hmulU:(420*(R:ℝ)*(zO:ℝ)/(zh:ℝ)) * ∑ d ∈ VO B (B6f45.Tiles.edge (J0_64+2*(i+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+2*(i+1))) d =
          (420*(R:ℝ)*(zO:ℝ)/(zh:ℝ)) * ∑ d ∈ Vu q B (B6f45.Tiles.edge (J0_64+2*(i+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+2*(i+1))) d +
          (420*(R:ℝ)*(zO:ℝ)/(zh:ℝ)) * ∑ d ∈ KB q B (B6f45.Tiles.edge (J0_64+2*(i+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+2*(i+1))) d := by
        rw [hsum_sp,mul_add]
      dsimp only at heU hdU ⊢
      refine ⟨by rw [heU.1,hdU.1,hcard_sp,Nat.add_mul,Nat.add_sub_cancel],?_⟩
      rw [Nat.cast_add,hoG]; linarith only [heU.2,hdU.2,hmulU]
  · have hbf := Bool.eq_false_iff.mpr hex
    have hqDvd:q ∣ zh^6 := zfg hbf
    refine ⟨fun i => eHi (i+1), fun i => eNz (i+1), ?_, ?_, ?_, ?_⟩
    · simp only [UA64,hbf,Bool.false_eq_true,↓reduceIte]; exact zbL
    · simp only [UI64,hbf,Bool.false_eq_true,↓reduceIte]; exact zbQ
    · intro i hi
      have h2 := heFit (i+1) (by dsimp only [zU_64,zD_64] at *; omega)
      exact ⟨h2.1.trans zbF, h2.2.trans I3⟩
    · intro i hi
      have heU := heBd (i+1) (by dsimp only [zU_64,zD_64] at *; omega)
      have hcopU:Vu q B (B6f45.Tiles.edge (J0_64+2*(i+1))) = VO B (B6f45.Tiles.edge (J0_64+2*(i+1))) := zdd hqDvd
      have hoG:VK64 q = QJ := by simp [VK64,hbf]
      refine ⟨by dsimp only; rw [heU.1]; unfold Jh JI; rw [hcopU], by dsimp only; rw [hcopU,hoG]; exact heU.2⟩

theorem zt9_64 {q:ℕ} (hq:EffMod64 q) :
    ∃ (fGHi fNzU:ℕ → ℕ),
      QT64 q = word (2^96) zP_64 fGHi ∧ QW64 q = word (2^96) zP_64 fNzU ∧
      (∀ k < zP_64, fGHi k < 2^70 ∧ fNzU k < 2^38) ∧
      (∀ k < zP_64,
        let jU := J0_64 + 4*(k+1)
        fNzU k = (JI q B (B6f45.Tiles.edge jU)).card*(jU+1) ∧
        (420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B (B6f45.Tiles.edge jU),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge jU) d ≤
          (fGHi k:ℝ) - VK64 q) := by
  obtain ⟨_,_,_,_,_,ze6,zfg⟩ := effMod64_props hq
  obtain ⟨eHi,eNz,heHi,heNz,heFit,heBd⟩ := zhx64
  have KD:2^69 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have Pm:2^37 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zbF:2^69 < 2^70 := Nat.pow_lt_pow_right (by decide) (by decide)
  have I3:2^37 < 2^38 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zpf:JB64 zbg64 = word (2^96) VA_64 (fun k => eHi (2*k)) := by rw [heHi]; exact IY64 eHi (fun i hi => (heFit i hi).1.trans KD)
  have ziK:JB64 zbi64 = word (2^96) VA_64 (fun k => eNz (2*k)) := by rw [heNz]; exact IY64 eNz (fun i hi => (heFit i hi).2.trans Pm)
  have zbL:zcR64.val = word (2^96) zP_64 (fun k => eHi (2*(k+1))) :=
    zcR64.property.trans (by rw [zpf]; exact zaM64 _ (fun k hk => (heFit (2*k) (by dsimp only [zU_64,VA_64] at *; omega)).1.trans KD))
  have zbQ:zc0_64.val = word (2^96) zP_64 (fun k => eNz (2*(k+1))) :=
    zc0_64.property.trans (by rw [ziK]; exact zaM64 _ (fun k hk => (heFit (2*k) (by dsimp only [zU_64,VA_64] at *; omega)).2.trans Pm))
  by_cases hex:JQ64 q = true
  · have hqPr:q.Prime := ze6 hex
    obtain ⟨dHi,dNz,hdHi,hdNz,hdFit,hdBd⟩ := zgN64 hex
    have zo8:JB64 (K6_64 q) = word (2^96) VA_64 (fun k => dHi (2*k)) := by rw [hdHi]; exact IY64 dHi (fun i hi => (hdFit i hi).1.trans KD)
    have ziH:JB64 (J5_64 q) = word (2^96) VA_64 (fun k => dNz (2*k)) := by rw [hdNz]; exact IY64 dNz (fun i hi => (hdFit i hi).2.trans Pm)
    have ze1:IB64 (JB64 (K6_64 q)) = word (2^96) zP_64 (fun k => dHi (2*(k+1))) := by
      rw [zo8]; exact zaM64 _ (fun k hk => (hdFit (2*k) (by dsimp only [zU_64,VA_64] at *; omega)).1.trans KD)
    have ze4:IB64 (JB64 (J5_64 q)) = word (2^96) zP_64 (fun k => dNz (2*(k+1))) := by
      rw [ziH]; exact zaM64 _ (fun k hk => (hdFit (2*k) (by dsimp only [zU_64,VA_64] at *; omega)).2.trans Pm)
    have hnz_le:∀ i < zU_64, dNz i ≤ eNz i := fun i hi => by
      rw [(heBd i hi).1,(hdBd i hi).1]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
    refine ⟨fun k => eHi (2*(k+1)) + dHi (2*(k+1)), fun k => eNz (2*(k+1)) - dNz (2*(k+1)), ?_, ?_, ?_, ?_⟩
    · simp only [QT64,hex,↓reduceIte,Zg]; rw [zbL,ze1,Z2]
    · simp only [QW64,hex,↓reduceIte,ZN]
      rw [zbQ,ze4,J4 _ _ _ _ (fun k hk => hnz_le (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega))]
    · intro k hk
      have h2 := heFit (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega)
      have h4 := hdFit (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega)
      have h69_add:2^69 + 2^69 = 2^70 := by rw [← Nat.two_mul,← pow_succ']
      exact ⟨(Nat.add_lt_add h2.1 h4.1).trans_le h69_add.le, lt_of_le_of_lt (Nat.sub_le _ _) (h2.2.trans I3)⟩
    · intro k hk
      obtain ⟨hu,hdisj⟩ := zgO (B:=B) (x:=B6f45.Tiles.edge (J0_64+4*(k+1))) hqPr
      have hsum_sp :
          (∑ d ∈ VO B (B6f45.Tiles.edge (J0_64+4*(k+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+4*(k+1))) d) =
            (∑ d ∈ Vu q B (B6f45.Tiles.edge (J0_64+4*(k+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+4*(k+1))) d) +
            (∑ d ∈ KB q B (B6f45.Tiles.edge (J0_64+4*(k+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+4*(k+1))) d) := by
        rw [hu,Finset.sum_union hdisj]
      have hcard_sp:Jh (VO B (B6f45.Tiles.edge (J0_64+4*(k+1)))) =
          (JI q B (B6f45.Tiles.edge (J0_64+4*(k+1)))).card + Jh (KB q B (B6f45.Tiles.edge (J0_64+4*(k+1)))) := by
        unfold Jh JI; rw [hu,Finset.filter_union,Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have heU := heBd (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega)
      have hdU := hdBd (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega)
      have h4U:J0_64 + 2*(2*(k+1)) = J0_64 + 4*(k+1) := by omega
      dsimp only at heU hdU ⊢; rw [h4U] at heU hdU
      have hoG:(VK64 q:ℝ) = (QJ:ℝ) + (Vc:ℝ) := by simp [VK64,hex]
      have hmulU:(420*(R:ℝ)*(zO:ℝ)/(zh:ℝ)) * ∑ d ∈ VO B (B6f45.Tiles.edge (J0_64+4*(k+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+4*(k+1))) d =
          (420*(R:ℝ)*(zO:ℝ)/(zh:ℝ)) * ∑ d ∈ Vu q B (B6f45.Tiles.edge (J0_64+4*(k+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+4*(k+1))) d +
          (420*(R:ℝ)*(zO:ℝ)/(zh:ℝ)) * ∑ d ∈ KB q B (B6f45.Tiles.edge (J0_64+4*(k+1))),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge (J0_64+4*(k+1))) d := by
        rw [hsum_sp,mul_add]
      refine ⟨by rw [heU.1,hdU.1,hcard_sp,Nat.add_mul,Nat.add_sub_cancel],?_⟩
      rw [Nat.cast_add,hoG]; linarith only [heU.2,hdU.2,hmulU]
  · have hbf := Bool.eq_false_iff.mpr hex
    have hqDvd:q ∣ zh^6 := zfg hbf
    refine ⟨fun k => eHi (2*(k+1)), fun k => eNz (2*(k+1)), ?_, ?_, ?_, ?_⟩
    · simp only [QT64,hbf,Bool.false_eq_true,↓reduceIte]; exact zbL
    · simp only [QW64,hbf,Bool.false_eq_true,↓reduceIte]; exact zbQ
    · intro k hk
      have h2 := heFit (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega)
      exact ⟨h2.1.trans zbF, h2.2.trans I3⟩
    · intro k hk
      have heU := heBd (2*(k+1)) (by dsimp only [zU_64,zP_64] at *; omega)
      have h4U:J0_64 + 2*(2*(k+1)) = J0_64 + 4*(k+1) := by omega
      dsimp only at heU ⊢; rw [h4U] at heU
      have hcopU:Vu q B (B6f45.Tiles.edge (J0_64+4*(k+1))) = VO B (B6f45.Tiles.edge (J0_64+4*(k+1))) := zdd hqDvd
      have hoG:VK64 q = QJ := by simp [VK64,hbf]
      refine ⟨by rw [heU.1]; unfold Jh JI; rw [hcopU], by rw [hcopU,hoG]; exact heU.2⟩

theorem znJ64 {q n:ℕ} (hq:EffMod64 q) (hn_lo:4000000000 ≤ n) (hn_hi:n ≤ Xcut64 q) :
    ∃ i < K3_64 q, B6f45.Tiles.edge (J0_64 + 2*i) ≤ n ∧ n ≤ B6f45.Tiles.edge (J0_64 + 2*(i+1)) := by
  obtain ⟨hS0,zpJ,zff⟩ := zbb64 hq
  have hn_pos:0 < n := by omega
  have heJ0:B6f45.Tiles.edge J0_64 ≤ n := le_trans (by rw [← edgeFast_eq]; decide +kernel:B6f45.Tiles.edge J0_64 ≤ 4000000000) hn_lo
  have zpj:J0_64 ≤ B6f45.Edges.YP n := (TilesChecked.cutoff (by decide +kernel) hn_pos).mp heJ0
  have hn_le_S:n ≤ B6f45.Tiles.edge (J0_64 + 2*K3_64 q) := hn_hi.trans zff
  by_cases hlt:B6f45.Edges.YP n < J0_64 + 2*K3_64 q
  · refine ⟨(B6f45.Edges.YP n - J0_64)/2, by omega, ?_, ?_⟩
    · exact (TilesChecked.cutoff (by dsimp only [J0_64,zD_64] at *; omega) hn_pos).mpr (by omega)
    · by_contra! hgt
      have hle := (TilesChecked.cutoff (by dsimp only [J0_64,zD_64] at *; omega) hn_pos).mp hgt.le; omega
  · refine ⟨K3_64 q - 1, by omega, ?_, ?_⟩
    · exact (TilesChecked.cutoff (by dsimp only [J0_64,zD_64] at *; omega) hn_pos).mpr (by omega)
    · simpa only [Nat.sub_add_cancel hS0] using hn_le_S

theorem znK64 {q n:ℕ} (hq:EffMod64 q) (hn_lo:4000000000 ≤ n) (hn_hi:n ≤ Xcut64 q) :
    ∃ k < Kt_64 q, B6f45.Tiles.edge (J0_64 + 4*k) ≤ n ∧ n ≤ B6f45.Tiles.edge (J0_64 + 4*(k+1)) := by
  obtain ⟨hS0,zpJ,zff⟩ := ES64 hq
  have hn_pos:0 < n := by omega
  have heJ0:B6f45.Tiles.edge J0_64 ≤ n := le_trans (by rw [← edgeFast_eq]; decide +kernel:B6f45.Tiles.edge J0_64 ≤ 4000000000) hn_lo
  have zpj:J0_64 ≤ B6f45.Edges.YP n := (TilesChecked.cutoff (by decide +kernel) hn_pos).mp heJ0
  have hn_le_S:n ≤ B6f45.Tiles.edge (J0_64 + 4*Kt_64 q) := hn_hi.trans zff
  by_cases hlt:B6f45.Edges.YP n < J0_64 + 4*Kt_64 q
  · refine ⟨(B6f45.Edges.YP n - J0_64)/4, by omega, ?_, ?_⟩
    · exact (TilesChecked.cutoff (by dsimp only [J0_64,zP_64] at *; omega) hn_pos).mpr (by omega)
    · by_contra! hgt
      have hle := (TilesChecked.cutoff (by dsimp only [J0_64,zP_64] at *; omega) hn_pos).mp hgt.le; omega
  · refine ⟨Kt_64 q - 1, by omega, ?_, ?_⟩
    · exact (TilesChecked.cutoff (by dsimp only [J0_64,zP_64] at *; omega) hn_pos).mpr (by omega)
    · simpa only [Nat.sub_add_cancel hS0] using hn_le_S

theorem grid_upper_sound_ev {q a:ℕ} (hq:EffMod64 q) (ha:a < q) (hc:a.Coprime q)
    {sHiFn:ℕ → ℕ} {sHiW:ℕ}
    (hsHiW:sHiW = word (2^96) zD_64 sHiFn)
    (hsHiFit:∀ i < zD_64, sHiFn i < 2^70)
    (hsHiBd:∀ i < zD_64,
      (420*(R:ℝ)) * ∑ k ∈ (range (B6f45.Tiles.edge (J0_64 + 2*(i+1)) + 1)).filter (fun k => k % q = a % q), B6f45.WheelCert.short B k ≤
      (sHiFn i:ℝ) - (Yc:ℝ))
    (hcheckHi:Zq EV64.val
      (Nat.add (Nat.mul KI64.val Zm) (Nat.mul sHiW (zQ64 q)))
      (PA64 q US64.val Jv64.val (UA64 q) (UI64 q) Jw64.val) = true) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
      psi q a n - (n:ℝ)/q.totient ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) := by
  obtain ⟨fGHi,fNzU,hgHiW,hnzUW,hgFit,hgBd⟩ := znu64 hq
  have zaH:2^48 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zdq:2^64 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zdp:2^22 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hxL:US64.val = word (2^96) zD_64 (fun i => B6f45.Tiles.edge (J0_64 + 2*i)) :=
    US64.property.trans (by rw [Uy64]; exact zaQ64 _ (fun i hi => (Ub64 hi).trans zaH))
  have hbud:Jv64.val = word (2^96) zD_64 KQ64 :=
    Jv64.property.trans (by rw [zgf64]; exact zaQ64 _ (fun i hi => (zbm64 hi).trans zdq))
  have hjU:Jw64.val = word (2^96) zD_64 (fun i => J0_64 + 2*(i+1) + 1) :=
    Jw64.property.trans (by rw [Pe64]; exact zaN64 _ (fun i hi => (by dsimp only [J0_64,zU_64] at *; omega:_ < 2^22).trans zdp))
  have hlim:∀ i < zD_64,
      B6f45.Tiles.edge (J0_64+2*i) < 2^48 ∧ KQ64 i < 2^64 ∧ fGHi i < 2^70 ∧ fNzU i < 2^38 ∧ J0_64+2*(i+1)+1 < 2^22 := fun i hi =>
    ⟨Ub64 (by dsimp only [zU_64,zD_64] at *; omega), zbm64 (by dsimp only [zU_64,zD_64] at *; omega),
     (hgFit i hi).1, (hgFit i hi).2, by dsimp only [J0_64,zD_64] at *; omega⟩
  obtain ⟨hmkHi,hfitReq,hnb⟩ := zjy64 hq KI64.property (zbb64 hq).2.1 hxL hbud hgHiW hnzUW hjU hlim
  have hsS_le:zQ64 q ≤ 10506 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have htop:EV64.val = zm 96 zD_64 * 2^(96 - 1) := by rw [EV64.property,KI64.property,Zh,ZP,Nat.one_shiftLeft]
  have Ug:KI64.val = word (2^96) zD_64 (fun _ => 1) := KI64.property.trans (QG 96 zD_64 (by decide))
  have hsHiLHS:Nat.add (Nat.mul KI64.val Zm) (Nat.mul sHiW (zQ64 q)) = word (2^96) zD_64 (fun i => Zm + zQ64 q * sHiFn i) := by
    have h1 := (congrArg (· * Zm) Ug).trans (ZQ _ _ _ _)
    have h2 := (congrArg (· * zQ64 q) hsHiW).trans (ZQ _ _ _ _)
    refine ((congrArg₂ (· + ·) h1 h2).trans (Z2 _ _ _ _)).trans ?_
    apply sum_congr rfl; intro i _; dsimp only; refine congrArg (· * (2^96)^i) ?_; ring
  have hcapB:Zm + 10507*2^70 < 2^95 := by decide +kernel
  have hfitHi:∀ i < zD_64, Zm + zQ64 q * sHiFn i < 2^(96 - 1) := fun i hi =>
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_lt_mul'' (by omega) (hsHiFit i hi)).le _) hcapB
  rw [PA64,htop,hmkHi,hsHiLHS] at hcheckHi
  have hvecHi := KZ (by decide) hfitHi hfitReq hcheckHi
  intro n hn_lo hn_hi
  obtain ⟨i,hi_stop,hni_lo,hni_hi⟩ := znJ64 hq hn_lo hn_hi
  have hi_int:i < zD_64 := hi_stop.trans_le (zbb64 hq).2.1
  have hhi_i := hvecHi i hi_int; simp only [if_pos hi_stop] at hhi_i
  have hnb_i := hnb i hi_int
  have hbd_i := hgBd i hi_int
  have hcheck_n := (Nat.le_sub_iff_add_le hnb_i).mp hhi_i
  exact zkb_upper hq ha hc (by dsimp only [J0_64]; omega) (by dsimp only [J0_64,zD_64] at *; omega) (by omega)
    hni_lo hni_hi zmn64 hbd_i.2 hbd_i.1.symm (hsHiBd i hi_int) (by omega)

theorem grid_upper_sound_st4 {q a:ℕ} (hq:EffMod64 q) (ha:a < q) (hc:a.Coprime q)
    {sHiFn:ℕ → ℕ} {sHiW:ℕ}
    (hsHiW:sHiW = word (2^96) zP_64 sHiFn)
    (hsHiFit:∀ k < zP_64, sHiFn k < 2^70)
    (hsHiBd:∀ k < zP_64,
      (420*(R:ℝ)) * ∑ m ∈ (range (B6f45.Tiles.edge (J0_64 + 4*(k+1)) + 1)).filter (fun m => m % q = a % q), B6f45.WheelCert.short B m ≤
      (sHiFn k:ℝ) - (Yc:ℝ))
    (hcheckHi:Zq F1_64.val
      (Nat.add (Nat.mul Kr64.val Zm) (Nat.mul sHiW (zQ64 q)))
      (Vf64 q Q5_64.val Yk64.val (QT64 q) (QW64 q) Yl64.val) = true) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
      psi q a n - (n:ℝ)/q.totient ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) := by
  obtain ⟨fGHi,fNzU,hgHiW,hnzUW,hgFit,hgBd⟩ := zt9_64 hq
  have zaH:2^48 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zdq:2^64 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have zdp:2^22 < 2^96 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hx4:zc3_64.val = word (2^96) VA_64 (fun k => B6f45.Tiles.edge (J0_64 + 4*k)) :=
    zc3_64.property.trans (by
      rw [Uy64,IY64 _ (fun i hi => (Ub64 hi).trans zaH)]
      exact zT fun k _ => by congr 1; omega)
  have hxL:Q5_64.val = word (2^96) zP_64 (fun k => B6f45.Tiles.edge (J0_64 + 4*k)) :=
    Q5_64.property.trans (by rw [hx4]; exact zaP64 _ (fun k hk => by
      have h := Ub64 (i:=2*k) (by dsimp only [zU_64,VA_64] at *; omega)
      rw [show J0_64 + 2*(2*k) = J0_64 + 4*k by omega] at h; exact h.trans zaH))
  have hbud:Yk64.val = word (2^96) zP_64 (fun k => KQ64 (2*k)) :=
    Yk64.property.trans (by
      rw [zgf64,IY64 _ (fun i hi => (zbm64 hi).trans zdq)]
      exact zaP64 _ (fun k hk => (zbm64 (i:=2*k) (by dsimp only [zU_64,VA_64] at *; omega)).trans zdq))
  have hjU:Yl64.val = word (2^96) zP_64 (fun k => J0_64 + 4*(k+1) + 1) :=
    Yl64.property.trans (by
      rw [Pe64,IY64 _ (fun i hi => (by dsimp only [J0_64,zU_64] at *; omega:_ < 2^22).trans zdp),
        zaM64 _ (fun k hk => (by dsimp only [J0_64,VA_64] at *; omega:_ < 2^22).trans zdp)]
      exact zT fun k _ => by omega)
  have hlim:∀ k < zP_64,
      B6f45.Tiles.edge (J0_64+4*k) < 2^48 ∧ KQ64 (2*k) < 2^64 ∧ fGHi k < 2^70 ∧ fNzU k < 2^38 ∧ J0_64+4*(k+1)+1 < 2^22 := fun k hk =>
    ⟨by have h := Ub64 (i:=2*k) (by dsimp only [zU_64,zP_64] at *; omega)
        rwa [show J0_64+2*(2*k) = J0_64+4*k by omega] at h,
     zbm64 (i:=2*k) (by dsimp only [zU_64,zP_64] at *; omega),
     (hgFit k hk).1, (hgFit k hk).2, by dsimp only [J0_64,zP_64] at *; omega⟩
  obtain ⟨hmkHi,hfitReq,hnb⟩ := zjy64 hq Kr64.property (ES64 hq).2.1 hxL hbud hgHiW hnzUW hjU hlim
  have hsS_le:zQ64 q ≤ 10506 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have htop:F1_64.val = zm 96 zP_64 * 2^(96 - 1) := by rw [F1_64.property,Kr64.property,Zh,ZP,Nat.one_shiftLeft]
  have Ug:Kr64.val = word (2^96) zP_64 (fun _ => 1) := Kr64.property.trans (QG 96 zP_64 (by decide))
  have hsHiLHS:Nat.add (Nat.mul Kr64.val Zm) (Nat.mul sHiW (zQ64 q)) = word (2^96) zP_64 (fun k => Zm + zQ64 q * sHiFn k) := by
    have h1 := (congrArg (· * Zm) Ug).trans (ZQ _ _ _ _)
    have h2 := (congrArg (· * zQ64 q) hsHiW).trans (ZQ _ _ _ _)
    refine ((congrArg₂ (· + ·) h1 h2).trans (Z2 _ _ _ _)).trans ?_
    apply sum_congr rfl; intro k _; dsimp only; refine congrArg (· * (2^96)^k) ?_; ring
  have hcapB:Zm + 10507*2^70 < 2^95 := by decide +kernel
  have hfitHi:∀ k < zP_64, Zm + zQ64 q * sHiFn k < 2^(96 - 1) := fun k hk =>
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_lt_mul'' (by omega) (hsHiFit k hk)).le _) hcapB
  rw [Vf64,htop,hmkHi,hsHiLHS] at hcheckHi
  have hvecHi := KZ (by decide) hfitHi hfitReq hcheckHi
  intro n hn_lo hn_hi
  obtain ⟨k,hk_stop,hnk_lo,hnk_hi⟩ := znK64 hq hn_lo hn_hi
  have hk_int:k < zP_64 := hk_stop.trans_le (ES64 hq).2.1
  have hhi_k := hvecHi k hk_int; simp only [if_pos hk_stop] at hhi_k
  have hnb_k := hnb k hk_int
  have hbd_k := hgBd k hk_int
  have hcheck_n := (Nat.le_sub_iff_add_le hnb_k).mp hhi_k
  exact zkb_upper hq ha hc (by dsimp only [J0_64]; omega) (by dsimp only [J0_64,zP_64] at *; omega) (by omega)
    hnk_lo hnk_hi zmo64 hbd_k.2 hbd_k.1.symm (hsHiBd k hk_int) (by omega)
end ReqVecs64

end
