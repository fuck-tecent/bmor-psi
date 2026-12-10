import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsB11

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_59 : List ℕ := [1,55,16,54,20,38,25,18,46,52,28,6,35,37,29,2,51,32,49,40,17,50,36,33,45,56,12,11,15,58,4,43,5,39,21,34,41,13,7,31,53,24,22,30,57,8,27,10,19,42,9,23,26,14,3,47,48,44]
theorem hgrp64_59 : JA 59 58 1 55 1 res64_59 = true := by decide +kernel
theorem hqb64_59 : Qb 59 res64_59 = true := by decide +kernel
theorem hall64_59 : res64_59.all (fun a => Nat.blt a 59 && Nat.beq (Nat.gcd a 59) 1) = true := by decide +kernel
noncomputable def chk64_59 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 59 18 27 res64_59) fun v1 =>
  zd (Vz 27 29 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Vz 27 29 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Vz 27 29 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (Yp 27 58 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (Yp 27 58 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (Yp 27 58 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 59 Q5_64.val Yk64.val (QT64 59) (QW64 59) Yl64.val) fun rH =>
  F5_64 59 0 58 6 12 rH res64_59 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_59 : {_u : PUnit // (Q9 zk0_64.val chk64_59) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_59 {a : ℕ} (ha : a < 59) (hc : a.Coprime 59) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 59 →
      psi 59 a n - (n : ℝ) / (59 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 59 := by unfold EffMod64; decide
  have za := tok64_59.property
  rw [Vi] at za
  unfold chk64_59 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 59 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_59 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_59
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 59) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 59 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 59) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_59 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 59 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_59 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 59) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 59 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_59 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 59) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 59) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_59 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 59 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_59 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 59) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 59 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_59 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 59) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 59) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 59) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 59) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 59) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 59) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_59 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 59) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 59) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_59 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 59) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_59 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 59) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 59) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 59) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_59 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_59).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_59 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_59.length = 58 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_31 : List ℕ := [1,3,9,27,19,26,16,17,20,29,25,13,8,24,10,30,28,22,4,12,5,15,14,11,2,6,18,23,7,21]
theorem hgrp64_31 : JA 31 30 1 3 1 res64_31 = true := by decide +kernel
theorem hqb64_31 : Qb 31 res64_31 = true := by decide +kernel
theorem hall64_31 : res64_31.all (fun a => Nat.blt a 31 && Nat.beq (Nat.gcd a 31) 1) = true := by decide +kernel
noncomputable def chk64_31 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 31 19 26 res64_31) fun v1 =>
  zd (Vz 26 15 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (Vz 26 15 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (Vz 26 15 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (Yp 26 30 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (Yp 26 30 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (Yp 26 30 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 31 Q5_64.val Yk64.val (QT64 31) (QW64 31) Yl64.val) fun rH =>
  zbn64 31 0 30 6 12 rH res64_31 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_31 : {_u : PUnit // (Q9 tok64_59.val chk64_31) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_31 {a : ℕ} (ha : a < 31) (hc : a.Coprime 31) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 31 →
      psi 31 a n - (n : ℝ) / (31 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 31 := by unfold EffMod64; decide
  have za := tok64_31.property
  rw [Vi] at za
  unfold chk64_31 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 31 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_31 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_31
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 31) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 31 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 31) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_31 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 31 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_31 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 31) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 31 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_31 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 31) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 31) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_31 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 31 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_31 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 31) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 31 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_31 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 31) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 31) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 31) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 31) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 31) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 31) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_31 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 31) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 31) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_31 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 31) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_31 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 31) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 31) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 31) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_31 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_31).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_31 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_31.length = 30 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_89 : List ℕ := [1,3,9,27,81,65,17,51,64,14,42,37,22,66,20,60,2,6,18,54,73,41,34,13,39,28,84,74,44,43,40,31,4,12,36,19,57,82,68,26,78,56,79,59,88,86,80,62,8,24,72,38,25,75,47,52,67,23,69,29,87,83,71,35,16,48,55,76,50,61,5,15,45,46,49,58,85,77,53,70,32,7,21,63,11,33,10,30]
theorem hgrp64_89 : JA 89 88 1 3 1 res64_89 = true := by decide +kernel
theorem hqb64_89 : Qb 89 res64_89 = true := by decide +kernel
theorem hall64_89 : res64_89.all (fun a => Nat.blt a 89 && Nat.beq (Nat.gcd a 89) 1) = true := by decide +kernel
noncomputable def chk64_89 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 89 18 27 res64_89) fun v1 =>
  zd (Vz 27 44 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Vz 27 44 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Vz 27 44 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (Yp 27 88 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (Yp 27 88 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (Yp 27 88 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 89 Q5_64.val Yk64.val (QT64 89) (QW64 89) Yl64.val) fun rH =>
  F5_64 89 0 88 6 12 rH res64_89 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_89 : {_u : PUnit // (Q9 tok64_31.val chk64_89) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_89 {a : ℕ} (ha : a < 89) (hc : a.Coprime 89) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 89 →
      psi 89 a n - (n : ℝ) / (89 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 89 := by unfold EffMod64; decide
  have za := tok64_89.property
  rw [Vi] at za
  unfold chk64_89 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 89 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_89 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_89
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 89) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 89 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 89) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_89 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 89 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_89 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 89) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 89 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_89 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 89) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 89) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_89 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 89 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_89 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 89) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 89 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_89 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 89) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 89) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 89) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 89) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 89) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 89) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_89 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 89) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 89) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_89 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 89) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_89 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 89) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 89) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 89) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_89 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_89).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_89 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_89.length = 88 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_53 : List ℕ := [1,3,9,27,28,31,40,14,42,20,7,21,10,30,37,5,15,45,29,34,49,41,17,51,47,35,52,50,44,26,25,22,13,39,11,33,46,32,43,23,16,48,38,8,24,19,4,12,36,2,6,18]
theorem hgrp64_53 : JA 53 52 1 3 1 res64_53 = true := by decide +kernel
theorem hqb64_53 : Qb 53 res64_53 = true := by decide +kernel
theorem hall64_53 : res64_53.all (fun a => Nat.blt a 53 && Nat.beq (Nat.gcd a 53) 1) = true := by decide +kernel
noncomputable def chk64_53 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 53 18 27 res64_53) fun v1 =>
  zd (Vz 27 26 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Vz 27 26 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zs 27 164021 v2) fun Zc =>
  zd (zG 16 27 (zs 27 119650 v1)) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Vz 27 26 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 94193 27) fun mq4 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 4 4 94193 mq4 v4) fun e4 =>
  zd (zG 16 27 (zs 27 119650 v4)) fun ZG =>
  zd (Yp 27 52 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 27 34921) fun Z8 =>
  zb (mSh 24909 27) fun mq5 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 Z8 5 7 49819 mq5 v5) fun e5 =>
  zd (Yp 27 52 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zG 13 27 (zs 27 15456 Zb)) fun ZD =>
  zd (Yp 27 52 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 53 Q5_64.val Yk64.val (QT64 53) (QW64 53) Yl64.val) fun rH =>
  F5_64 53 0 52 4 7 rH res64_53 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_53 : {_u : PUnit // (Q9 tok64_89.val chk64_53) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_53 {a : ℕ} (ha : a < 53) (hc : a.Coprime 53) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 53 →
      psi 53 a n - (n : ℝ) / (53 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 53 := by unfold EffMod64; decide
  have za := tok64_53.property
  rw [Vi] at za
  unfold chk64_53 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 53 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_53 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_53
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 53) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 53 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 53) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_53 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 53 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_53 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 53) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 53 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_53 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 53) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 53) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_53 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 53 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_53 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 53) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 53 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_53 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := hb2
  have Zp := zg64 (q := 53) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ hb1
  have Zf := zg64 (q := 53) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 53) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 53) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 53) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_53 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 53) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 53) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_53 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 53) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_53 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 53) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := zJ z1
  have ZL := zg64 (q := 53) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zK64 (zt64 Zz Zf (by decide +kernel)) (by decide +kernel) ZL
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 53) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_53 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_53).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_53 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_53.length = 52 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_29 : List ℕ := [1,18,5,3,25,15,9,17,16,27,22,19,23,8,28,11,24,26,4,14,20,12,13,2,7,10,6,21]
theorem hgrp64_29 : JA 29 28 1 18 1 res64_29 = true := by decide +kernel
theorem hqb64_29 : Qb 29 res64_29 = true := by decide +kernel
theorem hall64_29 : res64_29.all (fun a => Nat.blt a 29 && Nat.beq (Nat.gcd a 29) 1) = true := by decide +kernel
noncomputable def chk64_29 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 29 19 26 res64_29) fun v1 =>
  zd (Vz 26 14 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (Vz 26 14 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (Vz 26 14 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (Yp 26 28 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (Yp 26 28 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (Yp 26 28 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 29 Q5_64.val Yk64.val (QT64 29) (QW64 29) Yl64.val) fun rH =>
  zbn64 29 0 28 6 12 rH res64_29 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_29 : {_u : PUnit // (Q9 tok64_53.val chk64_29) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_29 {a : ℕ} (ha : a < 29) (hc : a.Coprime 29) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 29 →
      psi 29 a n - (n : ℝ) / (29 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 29 := by unfold EffMod64; decide
  have za := tok64_29.property
  rw [Vi] at za
  unfold chk64_29 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 29 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_29 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_29
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 29) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 29 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 29) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_29 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 29 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_29 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 29) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 29 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_29 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 29) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 29) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_29 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 29 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_29 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 29) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 29 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_29 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 29) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 29) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 29) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 29) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 29) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 29) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_29 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 29) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 29) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_29 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 29) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_29 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 29) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 29) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 29) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_29 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_29).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_29 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_29.length = 28 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
