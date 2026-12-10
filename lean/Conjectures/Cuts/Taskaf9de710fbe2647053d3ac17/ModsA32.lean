import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsA31

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_84 : List ℕ := [1,11,37,71,25,23,29,67,65,43,53,79,13,59,61,83,73,47,41,31,5,55,17,19]
theorem hgrp64_84 : EX 84 6 1 13 29 11 1 res64_84 = true := by decide +kernel
theorem hqb64_84 : Qb 84 res64_84 = true := by decide +kernel
theorem hall64_84 : res64_84.all (fun a => Nat.blt a 84 && Nat.beq (Nat.gcd a 84) 1) = true := by decide +kernel
noncomputable def chk64_84 : Bool :=
  zb (Nat.mul (zm 78 243918) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 279312) fun mW =>
  zd (QY64 84 20 26 res64_84) fun v1 =>
  zd (VY 26 6 1 1480132 1011049 true v1 v1) fun v2 =>
  zb (mSh 731752 26) fun mq2 =>
  zF (zI 1 1 26 52 zW zX m3 mW 19 mW 2 2 731752 mq2 v2) fun e2 =>
  zd (zs 26 833566 v2) fun ZE =>
  zd (VY 26 6 1 1573634 833566 false v1 ZE) fun v3 =>
  zb (mSh 554268 26) fun mq3 =>
  zF (zI 1 1 26 52 zW zX m3 mW 19 mW 3 3 554268 mq3 v3) fun e3 =>
  zd (zG 19 26 (zs 26 656084 v2)) fun Zc =>
  zd (zG 18 26 (zs 26 478600 v1)) fun V4 =>
  zd (zG 17 26 V4) fun Zb =>
  zd (zG 18 26 (zs 26 301120 v3)) fun ZF =>
  zd (zG 17 26 ZF) fun Zd =>
  zd (VY 26 6 1 656088 328042 true Zc Zc) fun v4 =>
  zb (mSh 26 139656) fun V3 =>
  zb (mSh 188391 26) fun mq4 =>
  zF (zI 1 2 26 52 zW zX m3 mW 18 V3 4 6 376782 mq4 v4) fun e4 =>
  zd (zG 17 26 (zs 26 239300 v4)) fun ZG =>
  zd (VY 26 6 1 239304 119650 false Zb ZG) fun v5 =>
  zb (mSh 26 69829) fun Z8 =>
  zb (mSh 49823 26) fun mq5 =>
  zF (zI 1 4 26 52 zW zX m3 mW 17 Z8 5 12 199293 mq5 v5) fun e5 =>
  zd (VY 26 6 1 150564 75280 true Zd Zd) fun v6 =>
  zb (mSh 26 69829) fun ZC =>
  zb (mSh 5452 26) fun mq6 =>
  zF (zI 1 4 26 52 zW zX m3 mW 17 ZC 6 12 21810 mq6 v6) fun e6 =>
  zd (zs 26 30909 v6) fun ZH =>
  zd (zs 26 30909 Zb) fun ZD =>
  zd (VY 26 6 1 61822 30909 false ZD ZH) fun v7 =>
  zb (Vf64 84 Q5_64.val Yk64.val (QT64 84) (QW64 84) Yl64.val) fun rH =>
  KR64 84 0 24 6 12 rH res64_84 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_84 : {_u : PUnit // (Q9 zk0_64.val chk64_84) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_84 {a : ℕ} (ha : a < 84) (hc : a.Coprime 84) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 84 →
      psi 84 a n - (n : ℝ) / (84 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 84 := by unfold EffMod64; decide
  have za := tok64_84.property
  rw [Vi] at za
  unfold chk64_84 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 243918) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 84 1 (index (zc 1) : zf B 1 → ℕ) (zo64 1 1) res64_84 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_84
  have hb1 : zH 1 1 0 (index (zc 1) : zf B 1 → ℕ) := Zv 1 1
  have hf1 := zg64 (q := 84) (L := 740064) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 740064 ≤ i → zi 84 B (index (zc 1) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 84) (L := 1011049) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_84 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 84 1 (index (zc 1) : zf B 2 → ℕ) (zp64 1 2) res64_84 v2 := by rwa [Yo64] at YA
  have hb2 : zH 1 1 0 (index (zc 1) : zf B 2 → ℕ) := Zv 1 2
  have hf2 := zg64 (q := 84) (L := 1011049) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 84 1 2 2 (index (zc 1)) (zp64 1 2) (zl64 1 2 2) (4 * 69824 + 16) res64_84 e2 := by rw [show zp64 1 2 = 1 * 1011049 by decide +kernel, show zl64 1 2 2 = 731752 by decide +kernel, show 4 * 69824 + 16 = 279312 by decide, ← Ym64 (index (zc 1) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 84) (L := 833566) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 84) (L := 833566) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_84 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 84 1 (index (zc 1) : zf B 3 → ℕ) (zp64 1 3) res64_84 v3 := by rwa [Yo64] at YB
  have hb3 : zH 1 1 0 (index (zc 1) : zf B 3 → ℕ) := Zv 1 3
  have hf3 := zg64 (q := 84) (L := 833566) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 84 1 3 3 (index (zc 1)) (zp64 1 3) (zl64 1 3 3) (4 * 69824 + 16) res64_84 e3 := by rw [show zp64 1 3 = 1 * 833566 by decide +kernel, show zl64 1 3 3 = 554268 by decide +kernel, show 4 * 69824 + 16 = 279312 by decide, ← Ym64 (index (zc 1) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 84) (L := 328042) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 84) (L := 239300) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 84) (L := 119650) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 84) (L := 150560) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 84) (L := 75280) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 84) (L := 328042) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_84 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 84) (L := 119650) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 84) (L := 119650) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_84 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 84) (L := 75280) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_84 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 84) (L := 30909) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 84) (L := 30909) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 84) (L := 30909) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_84 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_84).2.2 a ha hc
  have h := Uz64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_84 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_84.length = 24 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_92 : List ℕ := [1,9,81,85,29,77,49,73,13,25,41,47,55,35,39,75,31,3,27,59,71,87,45,37,57,53,17,61,89,65,33,21,5,91,83,11,7,63,15,43,19,79,67,51]
theorem hgrp64_92 : EX 92 11 1 45 47 9 1 res64_92 = true := by decide +kernel
theorem hqb64_92 : Qb 92 res64_92 = true := by decide +kernel
theorem hall64_92 : res64_92.all (fun a => Nat.blt a 92 && Nat.beq (Nat.gcd a 92) 1) = true := by decide +kernel
noncomputable def chk64_92 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 92 19 26 res64_92) fun v1 =>
  zd (VY 26 11 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (VY 26 11 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (VY 26 11 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (VY 26 11 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (VY 26 11 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (VY 26 11 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 92 Q5_64.val Yk64.val (QT64 92) (QW64 92) Yl64.val) fun rH =>
  zbn64 92 0 44 6 12 rH res64_92 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_92 : {_u : PUnit // (Q9 tok64_84.val chk64_92) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_92 {a : ℕ} (ha : a < 92) (hc : a.Coprime 92) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 92 →
      psi 92 a n - (n : ℝ) / (92 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 92 := by unfold EffMod64; decide
  have za := tok64_92.property
  rw [Vi] at za
  unfold chk64_92 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 92 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_92 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_92
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 92) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 92 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 92) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_92 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 92 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_92 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 92) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 92 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_92 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 92) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 92) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_92 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 92 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_92 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 92) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 92 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_92 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 92) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 92) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 92) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 92) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 92) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 92) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_92 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 92) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 92) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_92 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 92) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_92 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 92) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 92) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 92) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_92 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_92).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_92 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_92.length = 44 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_75 : List ℕ := [1,2,4,8,16,32,64,53,31,62,26,52,29,58,41,7,14,28,56,37,49,23,46,17,34,68,61,47,19,38,74,73,71,67,59,43,11,22,44,13]
theorem hgrp64_75 : zeh 75 10 1 2 26 res64_75 = true := by decide +kernel
theorem hqb64_75 : Qb 75 res64_75 = true := by decide +kernel
theorem hall64_75 : res64_75.all (fun a => Nat.blt a 75 && Nat.beq (Nat.gcd a 75) 1) = true := by decide +kernel
noncomputable def chk64_75 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 75 19 26 res64_75) fun v1 =>
  zd (Fq 26 10 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (Fq 26 10 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (Fq 26 10 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (Fq 26 10 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (Fq 26 10 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (Fq 26 10 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 75 Q5_64.val Yk64.val (QT64 75) (QW64 75) Yl64.val) fun rH =>
  zbn64 75 0 40 6 12 rH res64_75 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_75 : {_u : PUnit // (Q9 tok64_92.val chk64_75) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_75 {a : ℕ} (ha : a < 75) (hc : a.Coprime 75) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 75 →
      psi 75 a n - (n : ℝ) / (75 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 75 := by unfold EffMod64; decide
  have za := tok64_75.property
  rw [Vi] at za
  unfold chk64_75 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 75 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_75 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_75
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 75) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 75 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 75) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ zaU64 hgrp64_75 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 75 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_75 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 75) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 75 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_75 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 75) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 75) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ zaU64 hgrp64_75 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 75 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_75 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 75) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 75 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_75 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 75) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 75) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 75) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 75) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 75) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 75) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ zaU64 hgrp64_75 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 75) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 75) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ zaU64 hgrp64_75 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 75) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ zaU64 hgrp64_75 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 75) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 75) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 75) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ zaU64 hgrp64_75 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_75).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_75 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_75.length = 40 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
