import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsA11

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_63 : List ℕ := [1,46,37,50,32,23,43,25,16,8,53,44,22,4,58,29,11,2,55,10,19,41,59,5,34,52,61,62,17,26,13,31,40,20,38,47]
theorem hgrp64_63 : Ku 63 6 3 55 50 46 res64_63 = true := by decide +kernel
theorem hqb64_63 : Qb 63 res64_63 = true := by decide +kernel
theorem hall64_63 : res64_63.all (fun a => Nat.blt a 63 && Nat.beq (Nat.gcd a 63) 1) = true := by decide +kernel
noncomputable def chk64_63 : Bool :=
  zb (Nat.mul (zm 78 81306) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 93116) fun mW =>
  zd (QY64 63 18 26 res64_63) fun v1 =>
  zd (ZZ 26 6 3 493380 337017 true v1 v1) fun v2 =>
  zb (mSh 243916 26) fun mq2 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 2 2 243916 mq2 v2) fun e2 =>
  zd (zs 26 277856 v2) fun ZE =>
  zd (ZZ 26 6 3 524548 277856 false v1 ZE) fun v3 =>
  zb (mSh 184754 26) fun mq3 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 3 3 184754 mq3 v3) fun e3 =>
  zd (zs 26 218695 v2) fun Zc =>
  zd (zs 26 159534 v1) fun Zb =>
  zd (zG 16 26 (zs 26 100376 v3)) fun ZF =>
  zd (zG 15 26 ZF) fun Zd =>
  zd (ZZ 26 6 3 437394 218695 true Zc Zc) fun v4 =>
  zb (mSh 125592 26) fun mq4 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 4 4 125592 mq4 v4) fun e4 =>
  zd (zs 26 159534 v4) fun ZG =>
  zd (ZZ 26 6 3 319072 159534 false Zb ZG) fun v5 =>
  zb (mSh 66430 26) fun mq5 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 5 5 66430 mq5 v5) fun e5 =>
  zd (ZZ 26 6 3 50192 25094 true Zd Zd) fun v6 =>
  zb (mSh 26 23280) fun ZC =>
  zb (mSh 1815 26) fun mq6 =>
  zF (zI 3 4 26 52 zW zX m3 mW 15 ZC 6 12 7262 mq6 v6) fun e6 =>
  zd (zs 26 10303 v6) fun ZH =>
  zd (zG 15 26 (zs 26 41212 Zb)) fun Ju =>
  zd (zG 14 26 Ju) fun ZD =>
  zd (ZZ 26 6 3 20610 10303 false ZD ZH) fun v7 =>
  zb (PA64 63 US64.val Jv64.val (UA64 63) (UI64 63) Jw64.val) fun rH =>
  zeu64 63 0 36 4 5 rH res64_63 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_63 : {_u : PUnit // (Q9 zk0_64.val chk64_63) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_63 {a : ℕ} (ha : a < 63) (hc : a.Coprime 63) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 63 →
      psi 63 a n - (n : ℝ) / (63 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 63 := by unfold EffMod64; decide
  have za := tok64_63.property
  rw [Vi] at za
  unfold chk64_63 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 81306) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 63 3 (index (zc 3) : zf B 1 → ℕ) (zo64 3 1) res64_63 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_63
  have hb1 : zH 3 1 0 (index (zc 3) : zf B 1 → ℕ) := Zv 3 1
  have hf1 := zg64 (q := 63) (L := 246688) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 246688 ≤ i → zi 63 B (index (zc 3) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 63) (L := 337017) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Z5_64 hgrp64_63 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 63 3 (index (zc 3) : zf B 2 → ℕ) (zp64 3 2) res64_63 v2 := by rwa [Yo64] at YA
  have hb2 : zH 3 1 0 (index (zc 3) : zf B 2 → ℕ) := Zv 3 2
  have hf2 := zg64 (q := 63) (L := 337017) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 63 3 2 2 (index (zc 3)) (zp64 3 2) (zl64 3 2 2) (4 * 23275 + 16) res64_63 e2 := by rw [show zp64 3 2 = 1 * 337017 by decide +kernel, show zl64 3 2 2 = 243916 by decide +kernel, show 4 * 23275 + 16 = 93116 by decide, ← Ym64 (index (zc 3) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 63) (L := 277856) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 63) (L := 277856) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Z5_64 hgrp64_63 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 63 3 (index (zc 3) : zf B 3 → ℕ) (zp64 3 3) res64_63 v3 := by rwa [Yo64] at YB
  have hb3 : zH 3 1 0 (index (zc 3) : zf B 3 → ℕ) := Zv 3 3
  have hf3 := zg64 (q := 63) (L := 277856) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 63 3 3 3 (index (zc 3)) (zp64 3 3) (zl64 3 3 3) (4 * 23275 + 16) res64_63 e3 := by rw [show zp64 3 3 = 1 * 277856 by decide +kernel, show zl64 3 3 3 = 184754 by decide +kernel, show 4 * 23275 + 16 = 93116 by decide, ← Ym64 (index (zc 3) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := hb2
  have Zp := zg64 (q := 63) (L := 218695) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  refine ze64 za fun Zb YH za => ?_
  have z1 := hb1
  have Zf := zg64 (q := 63) (L := 159534) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zt64 hp1 hf1 (by decide +kernel)
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 63) (L := 50188) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 63) (L := 25094) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 63) (L := 218695) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Z5_64 hgrp64_63 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := hb4
  have ZK := zg64 (q := 63) (L := 159534) Zy (by decide +kernel)
  have YF := YN.symm ▸ zt64 hp4 hf4 (by decide +kernel)
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 63) (L := 159534) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Z5_64 hgrp64_63 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 63) (L := 25094) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Z5_64 hgrp64_63 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 63) (L := 10303) hb6 (by decide +kernel)
  refine ze64 za fun Ju YI1 za => ?_
  have Zw1 := zJ z1
  have ZL1 := zg64 (q := 63) (L := 20606) Zw1 (by decide +kernel)
  have YC1 := YI1.symm ▸ zK64 (zt64 Zz Zf (by decide +kernel)) (by decide +kernel) ZL1
  refine ze64 za fun ZD YI za => ?_
  have Zw := zJ Zw1
  have ZL := zg64 (q := 63) (L := 10303) Zw (by decide +kernel)
  have YC := YI.symm ▸ zK64 YC1 (by decide +kernel) ZL
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 63) (L := 10303) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Z5_64 hgrp64_63 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_63).2.2 a ha hc
  have h := zmy64 hq rfl (by decide) (by decide) rfl (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_63 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_63.length = 36 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_100 : List ℕ := [1,3,9,27,81,43,29,87,61,83,51,53,59,77,31,93,79,37,11,33,49,47,41,23,69,7,21,63,89,67,99,97,91,73,19,57,71,13,39,17]
theorem hgrp64_100 : zeh 100 10 1 3 51 res64_100 = true := by decide +kernel
theorem hqb64_100 : Qb 100 res64_100 = true := by decide +kernel
theorem hall64_100 : res64_100.all (fun a => Nat.blt a 100 && Nat.beq (Nat.gcd a 100) 1) = true := by decide +kernel
noncomputable def chk64_100 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 100 19 26 res64_100) fun v1 =>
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
  zb (Vf64 100 Q5_64.val Yk64.val (QT64 100) (QW64 100) Yl64.val) fun rH =>
  zbn64 100 0 40 6 12 rH res64_100 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_100 : {_u : PUnit // (Q9 tok64_63.val chk64_100) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_100 {a : ℕ} (ha : a < 100) (hc : a.Coprime 100) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 100 →
      psi 100 a n - (n : ℝ) / (100 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 100 := by unfold EffMod64; decide
  have za := tok64_100.property
  rw [Vi] at za
  unfold chk64_100 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 100 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_100 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_100
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 100) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 100 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 100) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ zaU64 hgrp64_100 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 100 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_100 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 100) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 100 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_100 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 100) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 100) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ zaU64 hgrp64_100 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 100 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_100 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 100) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 100 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_100 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 100) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 100) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 100) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 100) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 100) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 100) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ zaU64 hgrp64_100 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 100) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 100) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ zaU64 hgrp64_100 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 100) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ zaU64 hgrp64_100 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 100) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 100) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 100) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ zaU64 hgrp64_100 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_100).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_100 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_100.length = 40 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_88 : List ℕ := [1,3,9,27,81,67,25,75,49,59,23,69,31,5,15,45,47,53,71,37,21,63,13,39,29,87,85,79,61,7,43,41,35,17,51,65,19,57,83,73]
theorem hgrp64_88 : EX 88 10 1 21 23 3 1 res64_88 = true := by decide +kernel
theorem hqb64_88 : Qb 88 res64_88 = true := by decide +kernel
theorem hall64_88 : res64_88.all (fun a => Nat.blt a 88 && Nat.beq (Nat.gcd a 88) 1) = true := by decide +kernel
noncomputable def chk64_88 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 88 19 26 res64_88) fun v1 =>
  zd (VY 26 10 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (VY 26 10 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (VY 26 10 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (VY 26 10 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (VY 26 10 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (VY 26 10 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 88 Q5_64.val Yk64.val (QT64 88) (QW64 88) Yl64.val) fun rH =>
  zbn64 88 0 40 6 12 rH res64_88 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_88 : {_u : PUnit // (Q9 tok64_100.val chk64_88) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_88 {a : ℕ} (ha : a < 88) (hc : a.Coprime 88) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 88 →
      psi 88 a n - (n : ℝ) / (88 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 88 := by unfold EffMod64; decide
  have za := tok64_88.property
  rw [Vi] at za
  unfold chk64_88 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 88 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_88 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_88
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 88) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 88 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 88) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_88 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 88 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_88 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 88) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 88 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_88 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 88) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 88) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_88 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 88 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_88 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 88) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 88 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_88 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 88) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 88) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 88) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 88) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 88) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 88) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_88 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 88) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 88) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_88 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 88) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_88 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 88) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 88) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 88) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_88 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_88).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_88 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_88.length = 40 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
