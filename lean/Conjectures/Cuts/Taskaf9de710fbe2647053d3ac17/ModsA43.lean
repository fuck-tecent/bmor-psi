import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsA42

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_76 : List ℕ := [1,5,25,49,17,9,45,73,61,39,43,63,11,55,47,7,35,23,37,33,13,65,21,29,69,41,53,75,71,51,27,59,67,31,3,15]
theorem hgrp64_76 : EX 76 9 1 37 39 5 1 res64_76 = true := by decide +kernel
theorem hqb64_76 : Qb 76 res64_76 = true := by decide +kernel
theorem hall64_76 : res64_76.all (fun a => Nat.blt a 76 && Nat.beq (Nat.gcd a 76) 1) = true := by decide +kernel
noncomputable def chk64_76 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 76 19 26 res64_76) fun v1 =>
  zd (VY 26 9 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (VY 26 9 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (VY 26 9 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (VY 26 9 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (VY 26 9 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (VY 26 9 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 76 Q5_64.val Yk64.val (QT64 76) (QW64 76) Yl64.val) fun rH =>
  zbn64 76 0 36 6 12 rH res64_76 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_76 : {_u : PUnit // (Q9 zk0_64.val chk64_76) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_76 {a : ℕ} (ha : a < 76) (hc : a.Coprime 76) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 76 →
      psi 76 a n - (n : ℝ) / (76 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 76 := by unfold EffMod64; decide
  have za := tok64_76.property
  rw [Vi] at za
  unfold chk64_76 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 76 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_76 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_76
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 76) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 76 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 76) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_76 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 76 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_76 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 76) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 76 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_76 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 76) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 76) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_76 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 76 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_76 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 76) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 76 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_76 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 76) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 76) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 76) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 76) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 76) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 76) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_76 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 76) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 76) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_76 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 76) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_76 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 76) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 76) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 76) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_76 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_76).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_76 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_76.length = 36 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_99 : List ℕ := [1,4,16,64,58,34,37,49,97,91,67,70,82,31,25,89,59,38,53,14,56,26,5,20,80,23,92,71,86,47,10,40,61,46,85,43,73,94,79,19,76,7,28,13,52,98,95,83,35,41,65,62,50,2,8,32,29,17,68,74]
theorem hgrp64_99 : EX 99 15 1 10 89 4 1 res64_99 = true := by decide +kernel
theorem hqb64_99 : Qb 99 res64_99 = true := by decide +kernel
theorem hall64_99 : res64_99.all (fun a => Nat.blt a 99 && Nat.beq (Nat.gcd a 99) 1) = true := by decide +kernel
noncomputable def chk64_99 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 99 18 27 res64_99) fun v1 =>
  zd (VY 27 15 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (VY 27 15 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (VY 27 15 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (VY 27 15 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (VY 27 15 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (VY 27 15 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 99 Q5_64.val Yk64.val (QT64 99) (QW64 99) Yl64.val) fun rH =>
  F5_64 99 0 60 6 12 rH res64_99 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_99 : {_u : PUnit // (Q9 tok64_76.val chk64_99) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_99 {a : ℕ} (ha : a < 99) (hc : a.Coprime 99) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 99 →
      psi 99 a n - (n : ℝ) / (99 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 99 := by unfold EffMod64; decide
  have za := tok64_99.property
  rw [Vi] at za
  unfold chk64_99 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 99 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_99 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_99
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 99) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 99 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 99) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_99 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 99 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_99 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 99) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 99 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_99 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 99) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 99) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_99 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 99 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_99 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 99) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 99 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_99 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 99) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 99) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 99) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 99) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 99) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 99) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_99 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 99) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 99) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_99 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 99) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_99 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 99) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 99) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 99) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_99 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_99).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_99 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_99.length = 60 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_65 : List ℕ := [1,21,42,37,9,59,53,8,16,11,22,7,51,31,62,2,4,19,38,18,36,41,17,32,14,34,3,63,61,46,27,47,29,24,48,33,64,44,23,28,56,6,12,57,49,54,43,58]
theorem hgrp64_65 : zeh 65 6 2 42 21 res64_65 = true := by decide +kernel
theorem hqb64_65 : Qb 65 res64_65 = true := by decide +kernel
theorem hall64_65 : res64_65.all (fun a => Nat.blt a 65 && Nat.beq (Nat.gcd a 65) 1) = true := by decide +kernel
noncomputable def chk64_65 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 65 18 27 res64_65) fun v1 =>
  zd (Fq 27 6 2 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Fq 27 6 2 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zs 27 164021 v2) fun Zc =>
  zd (zs 27 119650 v1) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Fq 27 6 2 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 94193 27) fun mq4 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 4 4 94193 mq4 v4) fun e4 =>
  zd (zs 27 119650 v4) fun ZG =>
  zd (Fq 27 6 2 239304 119650 false Zb ZG) fun v5 =>
  zb (mSh 49821 27) fun mq5 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 5 5 49821 mq5 v5) fun e5 =>
  zd (Fq 27 6 2 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zG 14 27 (zs 27 30912 Zb)) fun Ju =>
  zd (zG 13 27 Ju) fun ZD =>
  zd (Fq 27 6 2 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 65 Q5_64.val Yk64.val (QT64 65) (QW64 65) Yl64.val) fun rH =>
  F5_64 65 0 48 4 5 rH res64_65 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_65 : {_u : PUnit // (Q9 tok64_99.val chk64_65) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_65 {a : ℕ} (ha : a < 65) (hc : a.Coprime 65) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 65 →
      psi 65 a n - (n : ℝ) / (65 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 65 := by unfold EffMod64; decide
  have za := tok64_65.property
  rw [Vi] at za
  unfold chk64_65 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 65 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_65 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_65
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 65) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 65 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 65) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ zaU64 hgrp64_65 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 65 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_65 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 65) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 65 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_65 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 65) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 65) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ zaU64 hgrp64_65 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 65 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_65 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 65) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 65 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_65 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := hb2
  have Zp := zg64 (q := 65) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  refine ze64 za fun Zb YH za => ?_
  have z1 := hb1
  have Zf := zg64 (q := 65) (L := 119650) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zt64 hp1 hf1 (by decide +kernel)
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 65) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 65) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 65) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ zaU64 hgrp64_65 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := hb4
  have ZK := zg64 (q := 65) (L := 119650) Zy (by decide +kernel)
  have YF := YN.symm ▸ zt64 hp4 hf4 (by decide +kernel)
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 65) (L := 119650) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ zaU64 hgrp64_65 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 65) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ zaU64 hgrp64_65 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 65) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun Ju YI1 za => ?_
  have Zw1 := zJ z1
  have ZL1 := zg64 (q := 65) (L := 15456) Zw1 (by decide +kernel)
  have YC1 := YI1.symm ▸ zK64 (zt64 Zz Zf (by decide +kernel)) (by decide +kernel) ZL1
  refine ze64 za fun ZD YI za => ?_
  have Zw := zJ Zw1
  have ZL := zg64 (q := 65) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zK64 YC1 (by decide +kernel) ZL
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 65) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ zaU64 hgrp64_65 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_65).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_65 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_65.length = 48 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
