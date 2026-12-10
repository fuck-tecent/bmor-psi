import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ModsA22

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

noncomputable def res64_85 : List ℕ := [1,13,3,39,9,32,27,11,81,33,73,14,49,42,62,41,84,72,82,46,76,53,58,74,4,52,12,71,36,43,23,44,16,38,48,29,59,2,7,6,21,18,63,54,19,77,57,61,69,47,37,56,26,83,78,79,64,67,22,31,66,8,28,24]
theorem hgrp64_85 : zeh 85 8 2 3 13 res64_85 = true := by decide +kernel
theorem hqb64_85 : Qb 85 res64_85 = true := by decide +kernel
theorem hall64_85 : res64_85.all (fun a => Nat.blt a 85 && Nat.beq (Nat.gcd a 85) 1) = true := by decide +kernel
noncomputable def chk64_85 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 85 18 27 res64_85) fun v1 =>
  zd (Fq 27 8 2 370036 252763 true v1 v1) fun v2 =>
  zb (mSh 182936 27) fun mq2 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 2 2 182936 mq2 v2) fun e2 =>
  zd (zs 27 208392 v2) fun ZE =>
  zd (Fq 27 8 2 393412 208392 false v1 ZE) fun v3 =>
  zb (mSh 138564 27) fun mq3 =>
  zF (zI 4 1 27 54 V0 V1 m3 mW 17 mW 3 3 138564 mq3 v3) fun e3 =>
  zd (zG 17 27 (zs 27 164022 v2)) fun Zc =>
  zd (zG 16 27 (zs 27 119652 v1)) fun V4 =>
  zd (zG 15 27 V4) fun Zb =>
  zd (zG 16 27 (zs 27 75280 v3)) fun ZF =>
  zd (zG 15 27 ZF) fun Zd =>
  zd (Fq 27 8 2 164026 82011 true Zc Zc) fun v4 =>
  zb (mSh 27 34921) fun V3 =>
  zb (mSh 47095 27) fun mq4 =>
  zF (zI 4 2 27 54 V0 V1 m3 mW 16 V3 4 6 94191 mq4 v4) fun e4 =>
  zd (zG 15 27 (zs 27 59826 v4)) fun ZG =>
  zd (Fq 27 8 2 59830 29913 false Zb ZG) fun v5 =>
  zb (mSh 27 17461) fun Z8 =>
  zb (mSh 12453 27) fun mq5 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 Z8 5 12 49814 mq5 v5) fun e5 =>
  zd (Fq 27 8 2 37644 18820 true Zd Zd) fun v6 =>
  zb (mSh 27 17461) fun ZC =>
  zb (mSh 1360 27) fun mq6 =>
  zF (zI 4 4 27 54 V0 V1 m3 mW 15 ZC 6 12 5443 mq6 v6) fun e6 =>
  zd (zs 27 7728 v6) fun ZH =>
  zd (zs 27 7728 Zb) fun ZD =>
  zd (Fq 27 8 2 15460 7728 false ZD ZH) fun v7 =>
  zb (Vf64 85 Q5_64.val Yk64.val (QT64 85) (QW64 85) Yl64.val) fun rH =>
  F5_64 85 0 64 6 12 rH res64_85 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_85 : {_u : PUnit // (Q9 zk0_64.val chk64_85) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_85 {a : ℕ} (ha : a < 85) (hc : a.Coprime 85) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 85 →
      psi 85 a n - (n : ℝ) / (85 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 85 := by unfold EffMod64; decide
  have za := tok64_85.property
  rw [Vi] at za
  unfold chk64_85 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 85 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_85 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_85
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 85) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 85 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 85) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ zaU64 hgrp64_85 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 85 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_85 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 85) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 85 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_85 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 85) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 85) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ zaU64 hgrp64_85 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 85 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_85 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 85) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 85 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_85 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 85) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 85) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 85) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 85) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 85) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 85) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ zaU64 hgrp64_85 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 85) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 85) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ zaU64 hgrp64_85 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 85) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ zaU64 hgrp64_85 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 85) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 85) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 85) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ zaU64 hgrp64_85 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_85).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_85 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_85.length = 64 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_60 : List ℕ := [1,37,49,13,41,17,29,53,31,7,19,43,11,47,59,23]
theorem hgrp64_60 : EX 60 4 1 31 41 37 1 res64_60 = true := by decide +kernel
theorem hqb64_60 : Qb 60 res64_60 = true := by decide +kernel
theorem hall64_60 : res64_60.all (fun a => Nat.blt a 60 && Nat.beq (Nat.gcd a 60) 1) = true := by decide +kernel
noncomputable def chk64_60 : Bool :=
  zb (Nat.mul (zm 78 243918) (Nat.sub (Nat.shiftLeft 1 26) 1)) fun m3 =>
  zb (mSh 26 279312) fun mW =>
  zd (QY64 60 20 26 res64_60) fun v1 =>
  zd (VY 26 4 1 1480132 1011049 true v1 v1) fun v2 =>
  zb (mSh 731752 26) fun mq2 =>
  zF (zI 1 1 26 52 zW zX m3 mW 19 mW 2 2 731752 mq2 v2) fun e2 =>
  zd (zs 26 833566 v2) fun ZE =>
  zd (VY 26 4 1 1573634 833566 false v1 ZE) fun v3 =>
  zb (mSh 554268 26) fun mq3 =>
  zF (zI 1 1 26 52 zW zX m3 mW 19 mW 3 3 554268 mq3 v3) fun e3 =>
  zd (zG 19 26 (zs 26 656084 v2)) fun Zc =>
  zd (zG 18 26 (zs 26 478600 v1)) fun V4 =>
  zd (zG 17 26 V4) fun Zb =>
  zd (zG 18 26 (zs 26 301120 v3)) fun ZF =>
  zd (zG 17 26 ZF) fun Zd =>
  zd (VY 26 4 1 656088 328042 true Zc Zc) fun v4 =>
  zb (mSh 26 139656) fun V3 =>
  zb (mSh 188391 26) fun mq4 =>
  zF (zI 1 2 26 52 zW zX m3 mW 18 V3 4 6 376782 mq4 v4) fun e4 =>
  zd (zG 17 26 (zs 26 239300 v4)) fun ZG =>
  zd (VY 26 4 1 239304 119650 false Zb ZG) fun v5 =>
  zb (mSh 26 69829) fun Z8 =>
  zb (mSh 49823 26) fun mq5 =>
  zF (zI 1 4 26 52 zW zX m3 mW 17 Z8 5 12 199293 mq5 v5) fun e5 =>
  zd (VY 26 4 1 150564 75280 true Zd Zd) fun v6 =>
  zb (mSh 26 69829) fun ZC =>
  zb (mSh 5452 26) fun mq6 =>
  zF (zI 1 4 26 52 zW zX m3 mW 17 ZC 6 12 21810 mq6 v6) fun e6 =>
  zd (zs 26 30909 v6) fun ZH =>
  zd (zs 26 30909 Zb) fun ZD =>
  zd (VY 26 4 1 61822 30909 false ZD ZH) fun v7 =>
  zb (Vf64 60 Q5_64.val Yk64.val (QT64 60) (QW64 60) Yl64.val) fun rH =>
  KR64 60 0 16 6 12 rH res64_60 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_60 : {_u : PUnit // (Q9 tok64_85.val chk64_60) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_60 {a : ℕ} (ha : a < 60) (hc : a.Coprime 60) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 60 →
      psi 60 a n - (n : ℝ) / (60 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 60 := by unfold EffMod64; decide
  have za := tok64_60.property
  rw [Vi] at za
  unfold chk64_60 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 26) 243918) (Nat.sub (Nat.shiftLeft 1 26) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 60 1 (index (zc 1) : zf B 1 → ℕ) (zo64 1 1) res64_60 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_60
  have hb1 : zH 1 1 0 (index (zc 1) : zf B 1 → ℕ) := Zv 1 1
  have hf1 := zg64 (q := 60) (L := 740064) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 740064 ≤ i → zi 60 B (index (zc 1) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 60) (L := 1011049) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_60 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 60 1 (index (zc 1) : zf B 2 → ℕ) (zp64 1 2) res64_60 v2 := by rwa [Yo64] at YA
  have hb2 : zH 1 1 0 (index (zc 1) : zf B 2 → ℕ) := Zv 1 2
  have hf2 := zg64 (q := 60) (L := 1011049) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 60 1 2 2 (index (zc 1)) (zp64 1 2) (zl64 1 2 2) (4 * 69824 + 16) res64_60 e2 := by rw [show zp64 1 2 = 1 * 1011049 by decide +kernel, show zl64 1 2 2 = 731752 by decide +kernel, show 4 * 69824 + 16 = 279312 by decide, ← Ym64 (index (zc 1) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 60) (L := 833566) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 60) (L := 833566) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_60 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 60 1 (index (zc 1) : zf B 3 → ℕ) (zp64 1 3) res64_60 v3 := by rwa [Yo64] at YB
  have hb3 : zH 1 1 0 (index (zc 1) : zf B 3 → ℕ) := Zv 1 3
  have hf3 := zg64 (q := 60) (L := 833566) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 zY64 zZ64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 60 1 3 3 (index (zc 1)) (zp64 1 3) (zl64 1 3 3) (4 * 69824 + 16) res64_60 e3 := by rw [show zp64 1 3 = 1 * 833566 by decide +kernel, show zl64 1 3 3 = 554268 by decide +kernel, show 4 * 69824 + 16 = 279312 by decide, ← Ym64 (index (zc 1) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 60) (L := 328042) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 60) (L := 239300) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 60) (L := 119650) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 60) (L := 150560) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 60) (L := 75280) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 60) (L := 328042) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_60 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 60) (L := 119650) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 60) (L := 119650) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_60 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 60) (L := 75280) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_60 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 zY64 zZ64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 60) (L := 30909) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 60) (L := 30909) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 60) (L := 30909) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_60 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_60).2.2 a ha hc
  have h := Uz64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_60 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_60.length = 16 := rfl; omega) zE
  rw [ha_eq] at h; exact h

noncomputable def res64_93 : List ℕ := [1,7,49,64,76,67,4,28,10,70,25,82,16,19,40,61,55,13,91,79,88,58,34,52,85,37,73,46,43,22,32,38,80,2,14,5,35,59,41,8,56,20,47,50,71,92,86,44,29,17,26,89,65,83,23,68,11,77,74,53]
theorem hgrp64_93 : EX 93 15 1 32 61 7 1 res64_93 = true := by decide +kernel
theorem hqb64_93 : Qb 93 res64_93 = true := by decide +kernel
theorem hall64_93 : res64_93.all (fun a => Nat.blt a 93 && Nat.beq (Nat.gcd a 93) 1) = true := by decide +kernel
noncomputable def chk64_93 : Bool :=
  zb (Nat.mul (zm 81 60979) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun m3 =>
  zb (mSh 27 69840) fun mW =>
  zd (QY64 93 18 27 res64_93) fun v1 =>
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
  zb (Vf64 93 Q5_64.val Yk64.val (QT64 93) (QW64 93) Yl64.val) fun rH =>
  F5_64 93 0 60 6 12 rH res64_93 e2 e3 e4 e5 e6 v7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def tok64_93 : {_u : PUnit // (Q9 tok64_60.val chk64_93) = true} := ⟨(), by decide +kernel⟩
theorem mod_ok_93 {a : ℕ} (ha : a < 93) (hc : a.Coprime 93) :
    ∀ n, 4000000000 ≤ n → n ≤ Xcut64 93 →
      psi 93 a n - (n : ℝ) / (93 : ℕ).totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hq : EffMod64 93 := by unfold EffMod64; decide
  have za := tok64_93.property
  rw [Vi] at za
  unfold chk64_93 at za
  refine zj64 za fun m3 hm3 za => ?_
  refine zj64 za fun mW hmW za => ?_
  have hm3' : m3 = Nat.mul (zm (3 * 27) 60979) (Nat.sub (Nat.shiftLeft 1 27) 1) := hm3
  refine ze64 za fun v1 hv1 za => ?_
  have hp1 : zS 93 4 (index (zc 4) : zf B 1 → ℕ) (zo64 4 1) res64_93 v1 := hv1.symm ▸ Vh64 hq (by decide +kernel) hall64_93
  have hb1 : zH 4 1 0 (index (zc 4) : zf B 1 → ℕ) := Zv 4 1
  have hf1 := zg64 (q := 93) (L := 185016) hb1 (by decide +kernel)
  have hz1 : ∀ a i, 185016 ≤ i → zi 93 B (index (zc 4) : zf B 1 → ℕ) a i = 0 := fun a i hi => Ve (by decide) (by decide) hi
  refine ze64 za fun v2 hv2 za => ?_
  have Yr := zy hb1 hb1
  have Yv := zg64 (q := 93) (L := 252763) Yr (by decide +kernel)
  have YA := hv2.symm ▸ Ji64 hgrp64_93 hp1 hp1 hf1 hf1 Yv (Or.inr hz1) (Or.inr hz1) sqT64 (by decide +kernel)
  have hp2 : zS 93 4 (index (zc 4) : zf B 2 → ℕ) (zp64 4 2) res64_93 v2 := by rwa [Yo64] at YA
  have hb2 : zH 4 1 0 (index (zc 4) : zf B 2 → ℕ) := Zv 4 2
  have hf2 := zg64 (q := 93) (L := 252763) hb2 (by decide +kernel)
  refine zj64 za fun mq2 hmq2 za => ?_
  refine zN64 za fun e2 he2 za => ?_
  have Yt := he2.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq2 hf2 hp2 (by decide +kernel)
  have he2' : Zt 93 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res64_93 e2 := by rw [show zp64 4 2 = 1 * 252763 by decide +kernel, show zl64 4 2 2 = 182936 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 2 → ℕ)]; exact Yt
  refine ze64 za fun ZE YJ za => ?_
  have YD := YJ.symm ▸ zt64 hp2 hf2 (by decide +kernel)
  have Yx := zg64 (q := 93) (L := 208392) hb2 (by decide +kernel)
  refine ze64 za fun v3 hv3 za => ?_
  have Ys := zy hb1 hb2
  have Yw := zg64 (q := 93) (L := 208392) Ys (by decide +kernel)
  have YB := hv3.symm ▸ Ji64 hgrp64_93 hp1 YD hf1 Yx Yw (Or.inr hz1) (Or.inl le_rfl) sqF64 (by decide +kernel)
  have hp3 : zS 93 4 (index (zc 4) : zf B 3 → ℕ) (zp64 4 3) res64_93 v3 := by rwa [Yo64] at YB
  have hb3 : zH 4 1 0 (index (zc 4) : zf B 3 → ℕ) := Zv 4 3
  have hf3 := zg64 (q := 93) (L := 208392) hb3 (by decide +kernel)
  refine zj64 za fun mq3 hmq3 za => ?_
  refine zN64 za fun e3 he3 za => ?_
  have Yu := he3.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmW hmq3 hf3 hp3 (by decide +kernel)
  have he3' : Zt 93 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res64_93 e3 := by rw [show zp64 4 3 = 1 * 208392 by decide +kernel, show zl64 4 3 3 = 138564 by decide +kernel, show 4 * 17456 + 16 = 69840 by decide, ← Ym64 (index (zc 4) : zf B 3 → ℕ)]; exact Yu
  refine ze64 za fun Zc YK za => ?_
  have z8 := zJ hb2
  have Zp := I0_64 (q := 93) (L := 82011) z8 (by decide +kernel)
  have ZA := YK.symm ▸ zK64 (zt64 hp2 hf2 (by decide +kernel)) (by decide +kernel) Zp
  refine ze64 za fun V4 Ko za => ?_
  have V2 := zJ hb1
  have Kl := zg64 (q := 93) (L := 59826) V2 (by decide +kernel)
  have Kn := Ko.symm ▸ zK64 (zt64 hp1 hf1 (by decide +kernel)) (by decide +kernel) Kl
  refine ze64 za fun Zb YH za => ?_
  have z1 := zJ V2
  have Zf := zg64 (q := 93) (L := 29913) z1 (by decide +kernel)
  have Zz := YH.symm ▸ zK64 Kn (by decide +kernel) Zf
  refine ze64 za fun ZF YM za => ?_
  have Zx := zJ hb3
  have Yy := Yn64 (q := 93) (L := 37640) Zx (by decide +kernel)
  have YE := YM.symm ▸ zK64 (zt64 hp3 hf3 (by decide +kernel)) (by decide +kernel) Yy
  refine ze64 za fun Zd YL za => ?_
  have z9 := zJ Zx
  have Za := Yn64 (q := 93) (L := 18820) z9 (by decide +kernel)
  have ZB := YL.symm ▸ zK64 YE (by decide +kernel) Za
  refine ze64 za fun v4 hv4 za => ?_
  have hb4 := zy z8 z8
  have hf4 := zg64 (q := 93) (L := 82011) hb4 (by decide +kernel)
  have hp4 := hv4.symm ▸ Ji64 hgrp64_93 ZA ZA Zp Zp hf4 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun V3 hmWC4 za => ?_
  refine zj64 za fun mq4 hmq4 za => ?_
  refine zN64 za fun e4 he4 za => ?_
  have he4' := he4.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC4 hmq4 hf4 hp4 (by decide +kernel)
  refine ze64 za fun ZG YN za => ?_
  have Zy := zJ hb4
  have ZK := VU64 (q := 93) (L := 29913) Zy (by decide +kernel)
  have YF := YN.symm ▸ zK64 (zt64 hp4 hf4 (by decide +kernel)) (by decide +kernel) ZK
  refine ze64 za fun v5 hv5 za => ?_
  have hb5 := zy z1 Zy
  have hf5 := zg64 (q := 93) (L := 29913) hb5 (by decide +kernel)
  have hp5 := hv5.symm ▸ Ji64 hgrp64_93 Zz YF Zf ZK hf5 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun Z8 hmWC5 za => ?_
  refine zj64 za fun mq5 hmq5 za => ?_
  refine zN64 za fun e5 he5 za => ?_
  have he5' := he5.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC5 hmq5 hf5 hp5 (by decide +kernel)
  refine ze64 za fun v6 hv6 za => ?_
  have hb6 := zy z9 z9
  have hf6 := zg64 (q := 93) (L := 18820) hb6 (by decide +kernel)
  have hp6 := hv6.symm ▸ Ji64 hgrp64_93 ZB ZB Za Za hf6 (Or.inl le_rfl) (Or.inl le_rfl) sqT64 (by decide +kernel)
  refine zj64 za fun ZC hmWC6 za => ?_
  refine zj64 za fun mq6 hmq6 za => ?_
  refine zN64 za fun e6 he6 za => ?_
  have he6' := he6.symm ▸ zM64 V6_64 V7_64 hm3' hmW hmWC6 hmq6 hf6 hp6 (by decide +kernel)
  refine ze64 za fun ZH YO za => ?_
  have YG := YO.symm ▸ zt64 hp6 hf6 (by decide +kernel)
  have Yz := zg64 (q := 93) (L := 7728) hb6 (by decide +kernel)
  refine ze64 za fun ZD YI za => ?_
  have Zw := z1
  have ZL := zg64 (q := 93) (L := 7728) Zw (by decide +kernel)
  have YC := YI.symm ▸ zt64 Zz Zf (by decide +kernel)
  refine ze64 za fun v7 hv7 za => ?_
  have hb7 := zy Zw hb6
  have hf7 := zg64 (q := 93) (L := 7728) hb7 (by decide +kernel)
  have hp7 := hv7.symm ▸ Ji64 hgrp64_93 YC YG ZL Yz hf7 (Or.inl le_rfl) (Or.inl le_rfl) sqF64 (by decide +kernel)
  refine zj64 za fun rH hrH za => ?_
  obtain ⟨idx, zE, ha_eq⟩ := (YZ hqb64_93).2.2 a ha hc
  have h := zbo64 hq rfl (by decide) (by decide) (by decide) (by decide) hb4 hb5 hb6 hb7 (by decide +kernel) (by decide +kernel) hrH hqb64_93 he2' he3' he4' he5' he6' hp7 za idx (Nat.zero_le _) (by have : res64_93.length = 60 := rfl; omega) zE
  rw [ha_eq] at h; exact h

end GridCheck64

end
