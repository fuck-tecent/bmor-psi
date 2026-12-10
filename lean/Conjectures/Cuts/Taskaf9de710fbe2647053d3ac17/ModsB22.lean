import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsB21

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_73 : List ℕ := [1,5,25,52,41,59,3,15,2,10,50,31,9,45,6,30,4,20,27,62,18,17,12,60,8,40,54,51,36,34,24,47,16,7,35,29,72,68,48,21,32,14,70,58,71,63,23,42,64,28,67,43,69,53,46,11,55,56,61,13,65,33,19,22,37,39,49,26,57,66,38,44]
theorem hgrp64_73 : JA 73 72 1 5 1 res64_73 = true := by decide +kernel
theorem hqb64_73 : Qb 73 res64_73 = true := by decide +kernel
theorem hall64_73 : res64_73.all (fun a => Nat.blt a 73 && Nat.beq (Nat.gcd a 73) 1) = true := by decide +kernel
noncomputable def chk64_73 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 73 18 27 res64_73) fun v1 =>
  zd (Vz 27 36 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Vz 27 36 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Vz 27 36 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (Yp 27 72 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (Yp 27 72 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (Yp 27 72 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 73 Q5_64.val Yk64.val (QT64 73) (QW64 73) Yl64.val) fun rH =>
  F5_64 73 0 72 6 12 rH res64_73 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_73 : {_u : PUnit // (Q9 zk0_64.val chk64_73) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_73 {a : ℕ} (ha : a < 73) (hc : a.Coprime 73) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 73 →
      psi 73 a n - (n : ℝ) / (73 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 73 := by unfold EffMod64; decide
  have za := tok64_73.property
  rw [Vi] at za
  unfold chk64_73 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 73 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_73 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_73
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 73) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 73 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 73) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_73 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 73 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_73 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 73) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 73 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_73 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 73) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 73) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_73 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 73 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_73 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 73) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 73 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_73 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 73) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 73) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 73) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 73) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 73) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 73) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_73 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 73) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 73) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ YT64 hgrp64_73 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 73) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_73 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 73) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 73) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 73) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_73 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_73).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_73 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_73.length = 72 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_41 : List ℕ := [1,24,2,7,4,14,8,28,16,15,32,30,23,19,5,38,10,35,20,29,40,17,39,34,37,27,33,13,25,26,9,11,18,22,36,3,31,6,21,12]
theorem hgrp64_41 : JA 41 40 1 24 1 res64_41 = true := by decide +kernel
theorem hqb64_41 : Qb 41 res64_41 = true := by decide +kernel
theorem hall64_41 : res64_41.all (fun a => Nat.blt a 41 && Nat.beq (Nat.gcd a 41) 1) = true := by decide +kernel
noncomputable def chk64_41 : Bool :=
  zb (Nat.mul (zm 78 81306) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 93116) fun mW =>
  zd (QY64 41 18 26 res64_41) fun v1 =>
  zd (Vz 26 20 1 493380 337017 true v1 v1) fun v2 =>
  zb (mSh 243916 26) fun mq2 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 2 2 243916 mq2 v2) fun e2 =>
  zd (zs 26 277856 v2) fun ZE =>
  zd (Vz 26 20 1 524548 277856 false v1 ZE) fun v3 =>
  zb (mSh 184754 26) fun mq3 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 3 3 184754 mq3 v3) fun e3 =>
  zd (zs 26 218695 v2) fun Zc =>
  zd (zs 26 159534 v1) fun Zb =>
  zd (zG 16 26 (zs 26 100376 v3)) fun ZF =>
  zd (zG 15 26 ZF) fun Zd =>
  zd (Vz 26 20 1 437394 218695 true Zc Zc) fun v4 =>
  zb (mSh 125592 26) fun mq4 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 4 4 125592 mq4 v4) fun e4 =>
  zd (zs 26 159534 v4) fun ZG =>
  zd (Vz 26 20 1 319072 159534 false Zb ZG) fun v5 =>
  zb (mSh 66430 26) fun mq5 =>
  zF (zI 3 1 26 52 zW zX m3 mW 17 mW 5 5 66430 mq5 v5) fun e5 =>
  zd (Yp 26 40 1 50192 25094 true Zd Zd) fun v6 =>
  zb (mSh 26 23280) fun ZC =>
  zb (mSh 1815 26) fun mq6 =>
  zF (zI 3 4 26 52 zW zX m3 mW 15 ZC 6 12 7262 mq6 v6) fun e6 =>
  zd (zs 26 10303 v6) fun ZH =>
  zd (zG 15 26 (zs 26 41212 Zb)) fun Ju =>
  zd (zG 14 26 Ju) fun ZD =>
  zd (Yp 26 40 1 20610 10303 false ZD ZH) fun v7 =>
  zb (PA64 41 US64.val Jv64.val (UA64 41) (UI64 41) Jw64.val) fun rH =>
  zeu64 41 0 40 4 5 rH res64_41 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_41 : {_u : PUnit // (Q9 tok64_73.val chk64_41) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_41 {a : ℕ} (ha : a < 41) (hc : a.Coprime 41) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 41 →
      psi 41 a n - (n : ℝ) / (41 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 41 := by unfold EffMod64; decide
  have za := tok64_41.property
  rw [Vi] at za
  unfold chk64_41 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 81306) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 41 3 (index (zc 3) : zf B 1 → ℕ) (zo64 3 1) res64_41 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_41
  have hb1 : zH 3 1 0 (index (zc 3) : zf B 1 → ℕ) := Zv 3 1
  have hf1 := zg64 (q := 41) (L := 246688) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 246688 ≤ i → zi 41 B (index (zc 3) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 41) (L := 337017) Yr (by decide +kernel)
  have YA := hv2.symm ▸ VL64 hgrp64_41 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 41 3 (index (zc 3) : zf B 2 → ℕ) (zp64 3 2) res64_41 v2 := by rwa [Yo64] at YA
  have hb2 : zH 3 1 0 (index (zc 3) : zf B 2 → ℕ) := Zv 3 2
  have hf2 := zg64 (q := 41) (L := 337017) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 41 3 2 2 (index (zc 3)) (zp64 3 2) (zl64 3 2 2) (4 * 23275 + 16) res64_41 e2 := by rw [show zp64 3 2 = 1 * 337017 by decide +kernel, show zl64 3 2 2 = 243916 by decide +kernel, show 4 * 23275 + 16 = 93116 by decide, ← Ym64 (index (zc 3) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 41) (L := 277856) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 41) (L := 277856) Ys (by decide +kernel)
  have YB := hv3.symm ▸ VL64 hgrp64_41 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 41 3 (index (zc 3) : zf B 3 → ℕ) (zp64 3 3) res64_41 v3 := by rwa [Yo64] at YB
  have hb3 : zH 3 1 0 (index (zc 3) : zf B 3 → ℕ) := Zv 3 3
  have hf3 := zg64 (q := 41) (L := 277856) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 41 3 3 3 (index (zc 3)) (zp64 3 3) (zl64 3 3 3) (4 * 23275 + 16) res64_41 e3 := by rw [show zp64 3 3 = 1 * 277856 by decide +kernel, show zl64 3 3 3 = 184754 by decide +kernel, show 4 * 23275 + 16 = 93116 by decide, ← Ym64 (index (zc 3) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := hb2
  have Zp := zg64 (q := 41) (L := 218695) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  refine ze64 za fun Zb YH za => ?_
  have z1 := hb1
  have Zf := zg64 (q := 41) (L := 159534) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zt64 hp1 hf1 (by decide +kernel)
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 41) (L := 50188) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 41) (L := 25094) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 41) (L := 218695) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ VL64 hgrp64_41 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := hb4
  have ZK := zg64 (q := 41) (L := 159534) Zy (by decide +kernel)
  have YF := YN.symm ▸ zt64 hp4 hf4 (by decide +kernel)
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 41) (L := 159534) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ VL64 hgrp64_41 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 41) (L := 25094) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ YT64 hgrp64_41 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 41) (L := 10303) hb6 (by decide +kernel)
  refine ze64 za fun Ju YI1 za => ?_
  have Zw1 := zJ z1
  have ZL1 := zg64 (q := 41) (L := 20606) Zw1 (by decide +kernel)
  have YC1 := YI1.symm ▸ zK64 (zt64 Zz Zf (by decide +kernel)) (by decide +kernel) ZL1
  refine ze64 za fun ZD YI za => ?_
  have Zw := zJ Zw1
  have ZL := zg64 (q := 41) (L := 10303) Zw (by decide +kernel)
  have YC := YI.symm ▸ zK64 YC1 (by decide +kernel) ZL
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 41) (L := 10303) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ YT64 hgrp64_41 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_41).2.2 a ha hc
  have h := zmy64 hq rfl (by decide) (by decide) rfl (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_41 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_41.length = 40 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_79 : List ℕ := [1,2,4,8,16,32,64,49,19,38,76,73,67,55,31,62,45,11,22,44,9,18,36,72,65,51,23,46,13,26,52,25,50,21,42,5,10,20,40,78,77,75,71,63,47,15,30,60,41,3,6,12,24,48,17,34,68,57,35,70,61,43,7,14,28,56,33,66,53,27,54,29,58,37,74,69,59,39]
theorem hgrp64_79 : Ku 79 39 1 78 2 1 res64_79 = true := by decide +kernel
theorem hqb64_79 : Qb 79 res64_79 = true := by decide +kernel
theorem hall64_79 : res64_79.all (fun a => Nat.blt a 79 && Nat.beq (Nat.gcd a 79) 1) = true := by decide +kernel
noncomputable def chk64_79 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 79 18 27 res64_79) fun v1 =>
  zd (ZZ 27 39 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (ZZ 27 39 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (ZZ 27 39 1 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (ZZ 27 39 1 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (ZZ 27 39 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (ZZ 27 39 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 79 Q5_64.val Yk64.val (QT64 79) (QW64 79) Yl64.val) fun rH =>
  F5_64 79 0 78 6 12 rH res64_79 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_79 : {_u : PUnit // (Q9 tok64_41.val chk64_79) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_79 {a : ℕ} (ha : a < 79) (hc : a.Coprime 79) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 79 →
      psi 79 a n - (n : ℝ) / (79 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 79 := by unfold EffMod64; decide
  have za := tok64_79.property
  rw [Vi] at za
  unfold chk64_79 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 79 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_79 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_79
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 79) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 79 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 79) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Z5_64 hgrp64_79 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 79 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_79 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 79) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 79 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_79 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 79) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 79) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Z5_64 hgrp64_79 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 79 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_79 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 79) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 79 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_79 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 79) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 79) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 79) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 79) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 79) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 79) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Z5_64 hgrp64_79 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 79) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 79) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Z5_64 hgrp64_79 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 79) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Z5_64 hgrp64_79 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 79) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 79) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 79) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Z5_64 hgrp64_79 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_79).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_79 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_79.length = 78 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_81 : List ℕ := [1,4,16,64,13,52,46,22,7,28,31,43,10,40,79,73,49,34,55,58,70,37,67,25,19,76,61,80,77,65,17,68,29,35,59,74,53,50,38,71,41,2,8,32,47,26,23,11,44,14,56,62,5,20]
theorem hgrp64_81 : Ku 81 27 1 80 4 1 res64_81 = true := by decide +kernel
theorem hqb64_81 : Qb 81 res64_81 = true := by decide +kernel
theorem hall64_81 : res64_81.all (fun a => Nat.blt a 81 && Nat.beq (Nat.gcd a 81) 1) = true := by decide +kernel
noncomputable def chk64_81 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 81 18 27 res64_81) fun v1 =>
  zd (ZZ 27 27 1 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (ZZ 27 27 1 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zs 27 164021 v2) fun Zc =>
  zd (zs 27 119650 v1) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (ZZ 27 27 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 94193 27) fun mq4 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 4 4 94193 mq4 v4) fun e4 =>
  zd (zs 27 119650 v4) fun ZG =>
  zd (ZZ 27 27 1 239304 119650 false Zb ZG) fun v5 =>
  zb (mSh 49821 27) fun mq5 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 5 5 49821 mq5 v5) fun e5 =>
  zd (ZZ 27 27 1 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zG 14 27 (zs 27 30912 Zb)) fun Ju =>
  zd (zG 13 27 Ju) fun ZD =>
  zd (ZZ 27 27 1 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 81 Q5_64.val Yk64.val (QT64 81) (QW64 81) Yl64.val) fun rH =>
  F5_64 81 0 54 4 5 rH res64_81 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_81 : {_u : PUnit // (Q9 tok64_79.val chk64_81) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_81 {a : ℕ} (ha : a < 81) (hc : a.Coprime 81) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 81 →
      psi 81 a n - (n : ℝ) / (81 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 81 := by unfold EffMod64; decide
  have za := tok64_81.property
  rw [Vi] at za
  unfold chk64_81 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 81 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_81 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_81
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 81) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 81 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 81) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Z5_64 hgrp64_81 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 81 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_81 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 81) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 81 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_81 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 81) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 81) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Z5_64 hgrp64_81 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 81 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_81 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 81) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 81 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_81 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := hb2
  have Zp := zg64 (q := 81) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  refine ze64 za fun Zb YH za => ?_
  have z1 := hb1
  have Zf := zg64 (q := 81) (L := 119650) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zt64 hp1 hf1 (by decide +kernel)
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 81) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 81) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 81) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Z5_64 hgrp64_81 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := hb4
  have ZK := zg64 (q := 81) (L := 119650) Zy (by decide +kernel)
  have YF := YN.symm ▸ zt64 hp4 hf4 (by decide +kernel)
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 81) (L := 119650) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Z5_64 hgrp64_81 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 81) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Z5_64 hgrp64_81 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 81) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun Ju YI1 za => ?_
  have Zw1 := zJ z1
  have ZL1 := zg64 (q := 81) (L := 15456) Zw1 (by decide +kernel)
  have YC1 := YI1.symm ▸ zK64 (zt64 Zz Zf (by decide +kernel)) (by decide +kernel) ZL1
  refine ze64 za fun ZD YI za => ?_
  have Zw := zJ Zw1
  have ZL := zg64 (q := 81) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zK64 YC1 (by decide +kernel) ZL
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 81) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Z5_64 hgrp64_81 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_81).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_81 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_81.length = 54 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_64 : List ℕ := [1,5,25,61,49,53,9,45,33,37,57,29,17,21,41,13,63,59,39,3,15,11,55,19,31,27,7,35,47,43,23,51]
theorem hgrp64_64 : Ku 64 16 1 63 5 1 res64_64 = true := by decide +kernel
theorem hqb64_64 : Qb 64 res64_64 = true := by decide +kernel
theorem hall64_64 : res64_64.all (fun a => Nat.blt a 64 && Nat.beq (Nat.gcd a 64) 1) = true := by decide +kernel
noncomputable def chk64_64 : Bool :=
  zb (Nat.mul (zm 78 121959) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 139664) fun mW =>
  zd (QY64 64 19 26 res64_64) fun v1 =>
  zd (ZZ 26 16 1 740068 505525 true v1 v1) fun v2 =>
  zb (mSh 365875 26) fun mq2 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 2 2 365875 mq2 v2) fun e2 =>
  zd (zs 26 416783 v2) fun ZE =>
  zd (ZZ 26 16 1 786819 416783 false v1 ZE) fun v3 =>
  zb (mSh 277132 26) fun mq3 =>
  zF (zI 2 1 26 52 zW zX m3 mW 18 mW 3 3 277132 mq3 v3) fun e3 =>
  zd (zG 18 26 (zs 26 328042 v2)) fun Zc =>
  zd (zG 17 26 (zs 26 239300 v1)) fun V4 =>
  zd (zG 16 26 V4) fun Zb =>
  zd (zG 17 26 (zs 26 150560 v3)) fun ZF =>
  zd (zG 16 26 ZF) fun Zd =>
  zd (ZZ 26 16 1 328046 164021 true Zc Zc) fun v4 =>
  zb (mSh 26 69832) fun V3 =>
  zb (mSh 94194 26) fun mq4 =>
  zF (zI 2 2 26 52 zW zX m3 mW 17 V3 4 6 188388 mq4 v4) fun e4 =>
  zd (zG 16 26 (zs 26 119650 v4)) fun ZG =>
  zd (ZZ 26 16 1 119654 59825 false Zb ZG) fun v5 =>
  zb (mSh 26 34916) fun Z8 =>
  zb (mSh 24910 26) fun mq5 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 Z8 5 12 99640 mq5 v5) fun e5 =>
  zd (ZZ 26 16 1 75284 37640 true Zd Zd) fun v6 =>
  zb (mSh 26 34917) fun ZC =>
  zb (mSh 2724 26) fun mq6 =>
  zF (zI 2 4 26 52 zW zX m3 mW 16 ZC 6 12 10899 mq6 v6) fun e6 =>
  zd (zs 26 15455 v6) fun ZH =>
  zd (zs 26 15455 Zb) fun ZD =>
  zd (ZZ 26 16 1 30914 15455 false ZD ZH) fun v7 =>
  zb (Vf64 64 Q5_64.val Yk64.val (QT64 64) (QW64 64) Yl64.val) fun rH =>
  zbn64 64 0 32 6 12 rH res64_64 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_64 : {_u : PUnit // (Q9 tok64_81.val chk64_64) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_64 {a : ℕ} (ha : a < 64) (hc : a.Coprime 64) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 64 →
      psi 64 a n - (n : ℝ) / (64 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 64 := by unfold EffMod64; decide
  have za := tok64_64.property
  rw [Vi] at za
  unfold chk64_64 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 121959) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 64 2 (index (zc 2) : zf B 1 → ℕ) (zo64 2 1) res64_64 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_64
  have hb1 : zH 2 1 0 (index (zc 2) : zf B 1 → ℕ) := Zv 2 1
  have hf1 := zg64 (q := 64) (L := 370032) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 370032 ≤ i → zi 64 B (index (zc 2) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 64) (L := 505525) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Z5_64 hgrp64_64 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 64 2 (index (zc 2) : zf B 2 → ℕ) (zp64 2 2) res64_64 v2 := by rwa [Yo64] at YA
  have hb2 : zH 2 1 0 (index (zc 2) : zf B 2 → ℕ) := Zv 2 2
  have hf2 := zg64 (q := 64) (L := 505525) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 64 2 2 2 (index (zc 2)) (zp64 2 2) (zl64 2 2 2) (4 * 34912 + 16) res64_64 e2 := by rw [show zp64 2 2 = 1 * 505525 by decide +kernel, show zl64 2 2 2 = 365875 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 64) (L := 416783) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 64) (L := 416783) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Z5_64 hgrp64_64 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 64 2 (index (zc 2) : zf B 3 → ℕ) (zp64 2 3) res64_64 v3 := by rwa [Yo64] at YB
  have hb3 : zH 2 1 0 (index (zc 2) : zf B 3 → ℕ) := Zv 2 3
  have hf3 := zg64 (q := 64) (L := 416783) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 64 2 3 3 (index (zc 2)) (zp64 2 3) (zl64 2 3 3) (4 * 34912 + 16) res64_64 e3 := by rw [show zp64 2 3 = 1 * 416783 by decide +kernel, show zl64 2 3 3 = 277132 by decide +kernel, show 4 * 34912 + 16 = 139664 by decide, ← Ym64 (index (zc 2) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 64) (L := 164021) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 64) (L := 119650) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 64) (L := 59825) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 64) (L := 75280) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 64) (L := 37640) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 64) (L := 164021) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Z5_64 hgrp64_64 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 64) (L := 59825) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 64) (L := 59825) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Z5_64 hgrp64_64 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 64) (L := 37640) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Z5_64 hgrp64_64 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 64) (L := 15455) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 64) (L := 15455) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 64) (L := 15455) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Z5_64 hgrp64_64 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_64).2.2 a ha hc
  have h := zet64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_64 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_64.length = 32 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
