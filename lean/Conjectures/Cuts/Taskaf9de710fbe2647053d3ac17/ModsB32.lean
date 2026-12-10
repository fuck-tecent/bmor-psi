import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsB31

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_49 : List ℕ := [1,33,11,20,23,24,8,19,39,13,37,45,15,5,18,6,2,17,22,40,46,48,16,38,29,26,25,41,30,10,36,12,4,34,44,31,43,47,32,27,9,3]
theorem hgrp64_49 : JA 49 42 1 33 1 res64_49 = true := by decide +kernel
theorem hqb64_49 : Qb 49 res64_49 = true := by decide +kernel
theorem hall64_49 : res64_49.all (fun a => Nat.blt a 49 && Nat.beq (Nat.gcd a 49) 1) = true := by decide +kernel
noncomputable def chk64_49 : Bool :=
  zb (Nat.mul (zm 78 81306) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 93116) fun mW =>
  zd (QY64 49 18 26 res64_49) fun v1 =>
  zd (Vz 26 21 1 493380 337017 true v1 v1) fun v2 =>
  zb (mSh 243916 26) fun mq2 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 2 2 243916 mq2 v2) fun e2 =>
  zd (zs 26 277856 v2) fun ZE =>
  zd (Vz 26 21 1 524548 277856 false v1 ZE) fun v3 =>
  zb (mSh 184754 26) fun mq3 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 3 3 184754 mq3 v3) fun e3 =>
  zd (zs 26 218695 v2) fun Zc =>
  zd (zs 26 159534 v1) fun Zb =>
  zd (zG 16 26 (zs 26 100376 v3)) fun ZF =>
  zd (zG 15 26 ZF) fun Zd =>
  zd (Vz 26 21 1 437394 218695 true Zc Zc) fun v4 =>
  zb (mSh 125592 26) fun mq4 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 4 4 125592 mq4 v4) fun e4 =>
  zd (zs 26 159534 v4) fun ZG =>
  zd (Vz 26 21 1 319072 159534 false Zb ZG) fun v5 =>
  zb (mSh 66430 26) fun mq5 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 5 5 66430 mq5 v5) fun e5 =>
  zd (Yp 26 42 1 50192 25094 true Zd Zd) fun v6 =>
  zb (mSh 26 23280) fun ZC =>
  zb (mSh 1815 26) fun mq6 =>
  zF (zI 3 4 26 52 zW zX m3 mW 15 ZC 6 12 7262 mq6 v6) fun e6 =>
  zd (zs 26 10303 v6) fun ZH =>
  zd (zG 15 26 (zs 26 41212 Zb)) fun Ju =>
  zd (zG 14 26 Ju) fun ZD =>
  zd (Yp 26 42 1 20610 10303 false ZD ZH) fun v7 =>
  zb (Vf64 49 Q5_64.val Yk64.val (QT64 49) (QW64 49) Yl64.val) fun rH =>
  Ir64 49 0 42 4 5 rH res64_49 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_49 : {_u : PUnit // (Q9 zk0_64.val chk64_49) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_49 {a : ℕ} (ha : a < 49) (hc : a.Coprime 49) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 49 →
      psi 49 a n - (n : ℝ) / (49 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 49 := by unfold EffMod64; decide
  have za := tok64_49.property
  rw [Vi] at za
  unfold chk64_49 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 81306) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 49 3 (index (zc 3) : zf B 1 → ℕ) (zo64 3 1) res64_49 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_49
  have hb1 : zH 3 1 0 (index (zc 3) : zf B 1 → ℕ) := Zv 3 1
  have hf1 := zg64 (q := 49) (L := 246688) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 246688 ≤ i → zi 49 B (index (zc 3) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 49) (L := 337017) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_49 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 49 3 (index (zc 3) : zf B 2 → ℕ) (zp64 3 2) res64_49 v2 := by rwa [Yo64] at YA
  have hb2 : zH 3 1 0 (index (zc 3) : zf B 2 → ℕ) := Zv 3 2
  have hf2 := zg64 (q := 49) (L := 337017) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 49 3 2 2 (index (zc 3)) (zp64 3 2) (zl64 3 2 2) (4 * 23275 + 16) res64_49 e2 := by rw [show zp64 3 2 = 1 * 337017 by decide +kernel, show zl64 3 2 2 = 243916 by decide +kernel, show 4 * 23275 + 16 = 93116 by decide, ← Ym64 (index (zc 3) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 49) (L := 277856) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 49) (L := 277856) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_49 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 49 3 (index (zc 3) : zf B 3 → ℕ) (zp64 3 3) res64_49 v3 := by rwa [Yo64] at YB
  have hb3 : zH 3 1 0 (index (zc 3) : zf B 3 → ℕ) := Zv 3 3
  have hf3 := zg64 (q := 49) (L := 277856) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 49 3 3 3 (index (zc 3)) (zp64 3 3) (zl64 3 3 3) (4 * 23275 + 16) res64_49 e3 := by rw [show zp64 3 3 = 1 * 277856 by decide +kernel, show zl64 3 3 3 = 184754 by decide +kernel, show 4 * 23275 + 16 = 93116 by decide, ← Ym64 (index (zc 3) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := hb2
  have Zp := zg64 (q := 49) (L := 218695) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  refine ze64 za fun Zb YH za => ?_
  have z1 := hb1
  have Zf := zg64 (q := 49) (L := 159534) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zt64 hp1 hf1 (by decide +kernel)
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 49) (L := 50188) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 49) (L := 25094) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 49) (L := 218695) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_49 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := hb4
  have ZK := zg64 (q := 49) (L := 159534) Zy (by decide +kernel)
  have YF := YN.symm ▸ zt64 hp4 hf4 (by decide +kernel)
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 49) (L := 159534) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ VL64 hgrp64_49 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 49) (L := 25094) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_49 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 49) (L := 10303) hb6 (by decide +kernel)
  refine ze64 za fun Ju YI1 za => ?_
  have Zw1 := zJ z1
  have ZL1 := zg64 (q := 49) (L := 20606) Zw1 (by decide +kernel)
  have YC1 := YI1.symm ▸ zK64 (zt64 Zz Zf (by decide +kernel)) (by decide +kernel) ZL1
  refine ze64 za fun ZD YI za => ?_
  have Zw := zJ Zw1
  have ZL := zg64 (q := 49) (L := 10303) Zw (by decide +kernel)
  have YC := YI.symm ▸ zK64 YC1 (by decide +kernel) ZL
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 49) (L := 10303) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_49 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_49).2.2 a ha hc
  have h := Fx64 hq rfl (by decide) (by decide) rfl (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_49 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_49.length = 42 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_97 : List ℕ := [1,5,25,28,43,21,8,40,6,30,53,71,64,29,48,46,36,83,27,38,93,77,94,82,22,13,65,34,73,74,79,7,35,78,2,10,50,56,86,42,16,80,12,60,9,45,31,58,96,92,72,69,54,76,89,57,91,67,44,26,33,68,49,51,61,14,70,59,4,20,3,15,75,84,32,63,24,23,18,90,62,19,95,87,47,41,11,55,81,17,85,37,88,52,66,39]
theorem hgrp64_97 : JA 97 96 1 5 1 res64_97 = true := by decide +kernel
theorem hqb64_97 : Qb 97 res64_97 = true := by decide +kernel
theorem hall64_97 : res64_97.all (fun a => Nat.blt a 97 && Nat.beq (Nat.gcd a 97) 1) = true := by decide +kernel
noncomputable def chk64_97 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 97 18 27 res64_97) fun v1 =>
  zd (Vz 27 48 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Vz_k 27 48 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Vz 27 48 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (Yp 27 96 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (Yp 27 96 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (Yp 27 96 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 97 Q5_64.val Yk64.val (QT64 97) (QW64 97) Yl64.val) fun rH =>
  F5_64 97 0 96 6 12 rH res64_97 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_97 : {_u : PUnit // (Q9 tok64_49.val chk64_97) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_97 {a : ℕ} (ha : a < 97) (hc : a.Coprime 97) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 97 →
      psi 97 a n - (n : ℝ) / (97 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 97 := by unfold EffMod64; decide
  have za := tok64_97.property
  rw [Vi] at za
  unfold chk64_97 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 97 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_97 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_97
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 97) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 97 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 97) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_97 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 97 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_97 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 97) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 97 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_97 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 97) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 97) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64_k hgrp64_97 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 97 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_97 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 97) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 97 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_97 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 97) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 97) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 97) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 97) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 97) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 97) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_97 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 97) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 97) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_97 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 97) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_97 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 97) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 97) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 97) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_97 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_97).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_97 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_97.length = 96 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_61 : List ℕ := [1,17,45,33,12,21,52,30,22,8,14,55,20,35,46,50,57,54,3,51,13,38,36,2,34,29,5,24,42,43,60,44,16,28,49,40,9,31,39,53,47,6,41,26,15,11,4,7,58,10,48,23,25,59,27,32,56,37,19,18]
theorem hgrp64_61 : JA 61 60 1 17 1 res64_61 = true := by decide +kernel
theorem hqb64_61 : Qb 61 res64_61 = true := by decide +kernel
theorem hall64_61 : res64_61.all (fun a => Nat.blt a 61 && Nat.beq (Nat.gcd a 61) 1) = true := by decide +kernel
noncomputable def chk64_61 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 61 18 27 res64_61) fun v1 =>
  zd (Vz 27 30 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Vz 27 30 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Vz 27 30 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (Yp 27 60 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (Yp 27 60 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (Yp 27 60 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 61 Q5_64.val Yk64.val (QT64 61) (QW64 61) Yl64.val) fun rH =>
  F5_64 61 0 60 6 12 rH res64_61 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_61 : {_u : PUnit // (Q9 tok64_97.val chk64_61) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_61 {a : ℕ} (ha : a < 61) (hc : a.Coprime 61) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 61 →
      psi 61 a n - (n : ℝ) / (61 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 61 := by unfold EffMod64; decide
  have za := tok64_61.property
  rw [Vi] at za
  unfold chk64_61 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 61 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_61 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_61
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 61) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 61 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 61) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_61 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 61 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_61 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 61) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 61 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_61 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 61) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 61) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_61 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 61 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_61 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 61) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 61 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_61 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 61) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 61) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 61) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 61) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 61) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 61) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_61 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 61) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 61) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_61 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 61) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_61 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 61) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 61) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 61) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_61 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_61).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_61 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_61.length = 60 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
