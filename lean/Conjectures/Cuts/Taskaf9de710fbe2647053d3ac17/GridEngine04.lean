import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.GridEngine03

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

set_option maxHeartbeats 1800000 in
theorem Fx64 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs3 : scaleOf64 q = 3)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : w4 = 4) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 3 c4 (w4 - 4) Z0) (hb5 : zH 3 c5 (w5 - 5) Z3)
    (hb6 : zH 3 4 6 Z4) (hb7 : zH 3 4 9 ZX)
    (hL4 : c4 * L_c64 3 4 c4 + (w4 - 4) ≤ zo64 3 4) (hL5 : c5 * L_c64 3 5 c5 + (w5 - 5) ≤ zo64 3 5)
    (hreqHi : ZY = Vf64 q Q5_64.val Yk64.val (QT64 q) (QW64 q) Yl64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 3 2 2 (index (zc 3)) (zp64 3 2) (zl64 3 2 2) (4 * 23275 + 16) res e2s)
    (he3 : Zt q 3 3 3 (index (zc 3)) (zp64 3 3) (zl64 3 3 3) (4 * 23275 + 16) res e3s)
    (he4 : Zt q 3 4 w4 (zq c4 Z0) (c4 * L_c64 3 4 c4) (zl64 3 4 w4) (4 * 23275 + 16) res e4s)
    (he5 : Zt q 3 5 w5 (zq c5 Z3) (c5 * L_c64 3 5 c5) (zl64 3 5 w5) (4 * 23275 + 16) res e5s)
    (he6 : Zt q 3 6 12 (zq 4 Z4) (4 * L_c64 3 6 4) (zl64 3 6 12) (4 * 23275 + 16) res e6s)
    (hc7 : zS q 3 ZX (L_c64 3 7 4) res c7s)
    (hok : Ir64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (ES64 hq).2.1
  have hw4b : 4 ≤ w4 ∧ w4 ≤ 6 := by omega
  unfold Ir64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zP_64 (Kt_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun QH hones104 hok => ?_
    refine zj64 hok fun Qa hones104M1 hok => ?_
    refine zj64 hok fun QL hmask104 hok => ?_
    refine zj64 hok fun QM hmask104M1 hok => ?_
    refine zj64 hok fun top104 htop104 hok => ?_
    refine zj64 hok fun top104M1 htop104M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun YR hmaskN52 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun Qs U7 hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun Vw hidx52 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun FU zqh hok => ?_
    refine zj64 hok fun FR zqf hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    refine zj64 hok fun tH2 Ep hok => ?_
    have hmask3_96' : FR = Nat.mul (zm (Nat.mul 96 3) 23275) (Nat.sub (Nat.shiftLeft 1 96) 1) := zqf
    have hms288' : FU = Vn 15 (Nat.mul 96 3) 104 := zqh
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zP_64) (R := 3) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23275) (r := 0) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask3_96' hones104 hms288' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zP_64) (R := 3) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23274) (r := 1) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask3_96' hones104M1 hms288' hdiffHi
    obtain ⟨tH2f, htH2W, Pz, htH2le, _⟩ := Jr64 (N := zP_64) (R := 3) (W4 := 104) (d := 15) (M4 := 23275) (lenR := 23274) (r := 2) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask3_96' hones104M1 hms288' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W; replace htH2W := Ep.trans htH2W
    by_cases hcapH : (!Zq top104 tH0 (Nat.mul QH ZI) || !Zq top104M1 tH1 (Nat.mul Qa ZI) ||
        !Zq top104M1 tH2 (Nat.mul Qa ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have ⟨hcap0, hcap1, hcap2⟩ := zkc64 hcapH
      have Jk : 2 ^ 93 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have Jm : ZI < 2 ^ 103 := by decide +kernel
      have htop104' : top104 = Nat.shiftLeft (zm 104 23275) (Nat.sub 104 1) := htop104.trans (congrArg₂ Nat.shiftLeft hones104 rfl)
      have htop104M1' : top104M1 = Nat.shiftLeft (zm 104 23274) (Nat.sub 104 1) := htop104M1.trans (congrArg₂ Nat.shiftLeft hones104M1 rfl)
      have Px : ∀ m < 23275, tH0f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JO m hm).trans Jk) (fun _ _ => Jm) htop104' htH0W (Jz64 (by decide) hones104) hcap0
      have Py : ∀ m < 23274, tH1f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (JP m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH1W (Jz64 (by decide) hones104M1) hcap1
      have Er : ∀ m < 23274, tH2f m ≤ ZI := YU64 (W4 := 104) (by decide) (fun m hm => (Pz m hm).trans Jk) (fun _ _ => Jm) htop104M1' htH2W (Jz64 (by decide) hones104M1) hcap2
      refine zcC64 hok fun q0 q1 q2 q3 hq03 hok => ?_
      have honesB0' : ZU = Nat.mul (zm 52 (2 * 23275 + 8)) Vb := honesB0
      have hmaskN52' : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 23275))) 1 := hmaskN52
      have hmask2W' : Yd = Nat.mul (zm 52 (2 * 23275 + 8)) (Nat.sub (Nat.shiftLeft 1 26) 1) := hmask2W
      have hmask2_52' : Qs = Nat.mul (zm 104 23275) (Nat.sub (Nat.shiftLeft 1 52) 1) := U7.trans (congrArg (Nat.mul · _) hones104)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 (4 * 23275))) 1 := hmaskWinW
      have hqZ := zbA64 (W := 26) (W2 := 52) (W4 := 104) (M4 := 23275) (QE := 16) (s := 3) (Jb := J0_64) (B0 := Vb)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2_52' hmask104 hidx52
      rw [hqZ] at hq03; simp only [Prod.mk.injEq] at hq03; obtain ⟨hq0, hq1, hq2, _⟩ := hq03
      refine zj64 hok fun q2m hq2m hok => ?_
      refine zj64 hok fun tHQ0 htHQ0 hok => ?_
      refine zj64 hok fun tHQ1 htHQ1 hok => ?_
      refine zj64 hok fun tHQ2 htHQ2 hok => ?_
      have hq75 : ∀ u < 4 * 23275, ZR Vb 3 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) (by omega)
      have Vr : 2 ^ 75 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
      have QB : 2 ^ 80 < 2 ^ 103 := Nat.pow_lt_pow_right (by decide) (by decide)
      have QK : 2 ^ 80 < 2 ^ 104 := Nat.pow_lt_pow_right (by decide) (by decide)
      have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 103 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 103 := (by decide +kernel); omega
      have hq2mW : q2m = word (2 ^ 104) 23274 (fun m => ZR Vb 3 J0_64 (4 * m + 2)) := hq2m.trans (VV64 (by decide) _ (fun m hm => (hq75 _ (by omega)).trans Vr) hq2 hmask104M1)
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 3 1) (count q B (zc 3) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs3] at h; exact h
      have hfit1 : ∀ i < zo64 3 1, count q B (zc 3) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs3]; exact hi); rw [hs3] at h; exact h
      have hW3 : zV 3 = 26 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW3] at Qd
      rcases hev : UU_hi 3 26 52 104 23275 16 w4 w5 12 16 ZU YR Yd Qs QL Y4 Qq Qe Vw Qt _ _ _ _ _ _ _ with ⟨okE, ⟨pH0, pH1, pH2, pH3⟩⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, U8, Fa, Pv, _, hpf80, hpfHZ⟩ :=
          zbz_hi (q := q) (s := 3) (a := a) (W := 26) (W2 := 52) (W4 := 104) (M4 := 23275) (M2 := 123344) (P6 := 41115) (QE := 16) (d7 := 14) (B0 := Vb)
            (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hc4 hc5 hw4b (fun _ => hw4) hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN52' hmask2W' hmask2_52' hmask104 hmaskWinW' JZ J1 hidx52 hmsExp7 hfit1 hev
        simp only [Bool.and_eq_true] at Qd
        obtain ⟨⟨Pp, Pq⟩, El⟩ := Qd
        have hH0 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JO m hm) (hq75 _ (by omega))) htop104' Fa (htHQ0.trans (Qw64 htH0W hq1)) Pp
        have hH1 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (JP m hm) (hq75 _ (by omega))) htop104M1'
          (VV64 (by decide) _ (fun m hm => (hpf80 _ (by omega)).trans QK) Pv hmask104M1) (htHQ1.trans (Qw64 htH1W hq2mW)) Pq
        have hH2 := YU64 (W4 := 104) (by decide) (fun m hm => (hpf80 _ (by omega)).trans QB) (fun m hm => hsum94 _ _ (Pz m hm) (hq75 _ (by omega))) htop104M1'
          (Us64 (M4 := 23275) (QP := 23274) (by decide) (fun m => pfH (4 * m)) (fun m hm => (hpf80 _ (by omega)).trans QK) U8)
          (htHQ2.trans (Qw64 htH2W (Us64 (M4 := 23275) (QP := 23274) (by decide) (fun m => ZR Vb 3 J0_64 (4 * m)) (fun m hm => (hq75 _ (by omega)).trans Vr) hq0))) El
        let tHAll : ℕ → ℕ := fun k => match k % 3 with | 0 => tH0f (k / 3) | 1 => tH1f (k / 3) | _ => tH2f (k / 3)
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 3) (st := 4) (N := zP_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun k => ZR Vb 3 J0_64 ((4 * (k + 1)) / 3)) (pfH := fun k => pfH ((4 * (k + 1)) / 3)) (tH := tHAll)
          (fun k hk => by
            have g := Ud64_hi (s := 3) (j := J0_64 + 4 * (k + 1)) (u := (4 * (k + 1)) / 3) (by decide) (by decide) hc4 hc5 hw4b hw5 (by omega) (by dsimp only [zP_64, zD_64] at *; omega) (by intro _; omega) (by intro _; omega) (by simp)
            exact hpfHZ ((4 * (k + 1)) / 3) (by dsimp only [zP_64] at hk; omega) (J0_64 + 4 * (k + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun k hk => by
            dsimp only [tHAll]; have hlt3 : k % 3 < 3 := Nat.mod_lt k (by decide); interval_cases hr : k % 3
            · rw [show 4 * (k + 1) / 3 = 4 * (k / 3) + 1 by omega]; exact hH0 (k / 3) (by dsimp only [zP_64] at hk; omega)
            · rw [show 4 * (k + 1) / 3 = 4 * (k / 3) + 2 by omega]; exact hH1 (k / 3) (by dsimp only [zP_64] at hk; omega)
            · rw [show 4 * (k + 1) / 3 = 4 * (1 + k / 3) by omega]; exact hH2 (k / 3) (by dsimp only [zP_64] at hk; omega))
          (fun k hk => by
            dsimp only [tHAll]; have hlt3 : k % 3 < 3 := Nat.mod_lt k (by decide); interval_cases hr : k % 3
            · exact Px (k / 3) (by dsimp only [zP_64] at hk; omega)
            · exact Py (k / 3) (by dsimp only [zP_64] at hk; omega)
            · exact Er (k / 3) (by dsimp only [zP_64] at hk; omega))
        have hsHiBd := EO_hi (by decide) (by decide) hw4b.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu Kr64.property F1_64.property hrb hs70
          (fun k hk => by
            have hkN := hk.trans_le Zu; have h1 := hsIneq k hkN
            have h2 : Zm + zQ64 q * tHAll k ≤ ZT 96 k ZY := by
              dsimp only [tHAll]; have hlt3 : k % 3 < 3 := Nat.mod_lt k (by decide); interval_cases hr : k % 3
              · have := htH0le (k / 3) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 3 * (k / 3) + 0 = k by omega] at this
              · have := htH1le (k / 3) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 3 * (k / 3) + 1 = k by omega] at this
              · have := htH2le (k / 3) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 3 * (k / 3) + 2 = k by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_st4 hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true

-- ============================================================
-- 16. Upper-bound-only Checker 7: F5_64 / zbo64 (s=4, st=4)
-- ============================================================
noncomputable def F5_64 (q lo cnt w4 w5 ZY : ℕ)
    (res : List ℕ) (e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)) (c7s : List ℕ) : Bool :=
  let stop := Kt_64 q
  let sS := zQ64 q
  if !Kh_hi zP_64 stop ZY then false
  else
    let M4 := 17456; let QP := 17455
    zb (zm 108 M4) fun Pc =>
    zb (zm 108 QP) fun zco =>
    zb (mSh 108 M4) fun zdN =>
    zb (Nat.shiftLeft Pc 107) fun top108 =>
    zb (Nat.shiftLeft zco 107) fun top108M1 =>
    zb (Nat.mul (zm 54 34920) Ke) fun ZU =>
    zb (mSh 54 34912) fun zci =>
    zb (Nat.mul (zm 54 34920) (Nat.sub (Nat.shiftLeft 1 27) 1)) fun Yd =>
    zb (Nat.mul Pc (Nat.sub (Nat.shiftLeft 1 54) 1)) fun zcf =>
    zb (mSh 27 69824) fun Y4 =>
    zb (Nat.mul (zm 16 92508) (Nat.sub (Nat.shiftLeft 1 8) 1)) fun Qq =>
    zb (Nat.mul (zm 48 30836) (Nat.sub (Nat.shiftLeft 1 16) 1)) fun Qe =>
    zd (JG 16 54) fun zdG =>
    zd (Q8 13 27 108) fun Qt =>
    zd (Vn 15 384 108) fun IJ =>
    zb (Nat.mul (zm 384 M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) fun JE =>
    zb (Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) fun diffHi =>
    zb (V8 4 108 stop 0 sS JE Pc IJ diffHi) fun tH0 =>
    zb (V8 4 108 stop 1 sS JE Pc IJ diffHi) fun tH1 =>
    zb (V8 4 108 stop 2 sS JE Pc IJ diffHi) fun tH2 =>
    zb (V8 4 108 stop 3 sS JE zco IJ diffHi) fun tH3 =>
    if !Zq top108 tH0 (Nat.mul Pc ZI) || !Zq top108 tH1 (Nat.mul Pc ZI) ||
       !Zq top108 tH2 (Nat.mul Pc ZI) || !Zq top108M1 tH3 (Nat.mul zco ZI) then false
    else
      Io (UV 54 108 M4 16 4 J0_64 (Qf 4 false) (Qg 4 false) (Qh 4 4 false) (Qi 4 5 false) (Qj 4 6 false) (Qk 4 7 false)
          ZU zci zcf zdN zdG false 0 0 0 0 0 0 0 0 0 0 0 0 0) fun q0 q1 q2 q3 =>
      zb (Nat.add tH0 q1) fun tHQ0 =>
      zb (Nat.add tH1 q2) fun tHQ1 =>
      zb (Nat.add tH2 q3) fun tHQ2 =>
      zb (Nat.add tH3 (Nat.shiftRight q0 108)) fun tHQ3 =>
      Iq lo cnt fun idx =>
        match UU_hi 4 27 54 108 M4 16 w4 w5 12 16
            ZU zci Yd zcf zdN Y4 Qq Qe zdG Qt
            (JK64 q (res.getD idx 0))
            (e2s.getD idx (0, 0, 0)) (e3s.getD idx (0, 0, 0)) (e4s.getD idx (0, 0, 0))
            (e5s.getD idx (0, 0, 0)) (e6s.getD idx (0, 0, 0)) (c7s.getD idx 0) with
        | (false, _) => false
        | (true, (pH0, pH1, pH2, pH3)) =>
          Zq top108 pH1 tHQ0 && Zq top108 pH2 tHQ1 && Zq top108 pH3 tHQ2 &&
          Zq top108M1 (Nat.shiftRight pH0 108) tHQ3

set_option maxHeartbeats 1600000 in
theorem zbo64 {q lo cnt c4 c5 w4 w5 ZY : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {res c7s : List ℕ} {e2s e3s e4s e5s e6s : List (ℕ × ℕ × ℕ)}
    (hq : EffMod64 q) (hs4 : scaleOf64 q = 4)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5) (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH 4 c4 (w4 - 4) Z0) (hb5 : zH 4 c5 (w5 - 5) Z3)
    (hb6 : zH 4 4 6 Z4) (hb7 : zH 4 4 9 ZX)
    (hL4 : c4 * L_c64 4 4 c4 + (w4 - 4) ≤ zo64 4 4) (hL5 : c5 * L_c64 4 5 c5 + (w5 - 5) ≤ zo64 4 5)
    (hreqHi : ZY = Vf64 q Q5_64.val Yk64.val (QT64 q) (QW64 q) Yl64.val)
    (hvu : Qb q res = true)
    (he2 : Zt q 4 2 2 (index (zc 4)) (zp64 4 2) (zl64 4 2 2) (4 * 17456 + 16) res e2s)
    (he3 : Zt q 4 3 3 (index (zc 4)) (zp64 4 3) (zl64 4 3 3) (4 * 17456 + 16) res e3s)
    (he4 : Zt q 4 4 w4 (zq c4 Z0) (c4 * L_c64 4 4 c4) (zl64 4 4 w4) (4 * 17456 + 16) res e4s)
    (he5 : Zt q 4 5 w5 (zq c5 Z3) (c5 * L_c64 4 5 c5) (zl64 4 5 w5) (4 * 17456 + 16) res e5s)
    (he6 : Zt q 4 6 12 (zq 4 Z4) (4 * L_c64 4 6 4) (zl64 4 6 12) (4 * 17456 + 16) res e6s)
    (hc7 : zS q 4 ZX (L_c64 4 7 4) res c7s)
    (hok : F5_64 q lo cnt w4 w5 ZY res e2s e3s e4s e5s e6s c7s = true) :
    ∀ idx, lo ≤ idx → idx < lo + cnt → idx < res.length →
      let a := res.getD idx 0
      ∀ n, 4000000000 ≤ n → n ≤ Xcut64 q →
        psi q a n - (n : ℝ) / q.totient ≤ (n : ℝ) / (840 * Real.log ((2 * n + 1 : ℕ) : ℝ)) := by
  have hsS_props := EM64 hq
  have Zu := (ES64 hq).2.1
  unfold F5_64 at hok; dsimp only at hok
  by_cases hrb : Kh_hi zP_64 (Kt_64 q) ZY = true
  · rw [hrb, Bool.not_true, if_neg Bool.false_ne_true] at hok
    obtain ⟨hhiW, h95, hhiB, _⟩ := Fy_hi Zu hrb
    refine zj64 hok fun Pc hones108 hok => ?_
    refine zj64 hok fun zco hones108M1 hok => ?_
    refine zj64 hok fun zdN hmask108 hok => ?_
    refine zj64 hok fun top108 htop108 hok => ?_
    refine zj64 hok fun top108M1 htop108M1 hok => ?_
    refine zj64 hok fun ZU honesB0 hok => ?_
    refine zj64 hok fun zci hmaskN54 hok => ?_
    refine zj64 hok fun Yd hmask2W hok => ?_
    refine zj64 hok fun zcf zqe hok => ?_
    refine zj64 hok fun Y4 hmaskWinW hok => ?_
    refine zj64 hok fun Qq JZ hok => ?_
    refine zj64 hok fun Qe J1 hok => ?_
    refine ze64 hok fun zdG hidx54 hok => ?_
    refine ze64 hok fun Qt hmsExp7 hok => ?_
    refine ze64 hok fun IJ zqj hok => ?_
    refine zj64 hok fun JE zfo hok => ?_
    refine zj64 hok fun diffHi hdiffHi hok => ?_
    refine zj64 hok fun tH0 UC hok => ?_
    refine zj64 hok fun tH1 UD hok => ?_
    refine zj64 hok fun tH2 Ep hok => ?_
    refine zj64 hok fun tH3 zb4 hok => ?_
    have hmask4_96' : JE = Nat.mul (zm (Nat.mul 96 4) 17456) (Nat.sub (Nat.shiftLeft 1 96) 1) := zfo
    have hms384' : IJ = Vn 15 (Nat.mul 96 4) 108 := zqj
    obtain ⟨tH0f, htH0W, JO, htH0le, _⟩ := Jr64 (N := zP_64) (R := 4) (W4 := 108) (d := 15) (M4 := 17456) (lenR := 17456) (r := 0) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones108 hms384' hdiffHi
    obtain ⟨tH1f, htH1W, JP, htH1le, _⟩ := Jr64 (N := zP_64) (R := 4) (W4 := 108) (d := 15) (M4 := 17456) (lenR := 17456) (r := 1) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones108 hms384' hdiffHi
    obtain ⟨tH2f, htH2W, Pz, htH2le, _⟩ := Jr64 (N := zP_64) (R := 4) (W4 := 108) (d := 15) (M4 := 17456) (lenR := 17456) (r := 2) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones108 hms384' hdiffHi
    obtain ⟨tH3f, htH3W, FM, htH3le, _⟩ := Jr64 (N := zP_64) (R := 4) (W4 := 108) (d := 15) (M4 := 17456) (lenR := 17455) (r := 3) (by decide) (by decide) (by decide) (by decide) Zu (by decide) (by decide) (by decide) (by decide) hsS_props.1 hhiW h95 hhiB hmask4_96' hones108M1 hms384' hdiffHi
    replace htH0W := UC.trans htH0W; replace htH1W := UD.trans htH1W; replace htH2W := Ep.trans htH2W; replace htH3W := zb4.trans htH3W
    by_cases hcapH : (!Zq top108 tH0 (Nat.mul Pc ZI) || !Zq top108 tH1 (Nat.mul Pc ZI) ||
        !Zq top108 tH2 (Nat.mul Pc ZI) || !Zq top108M1 tH3 (Nat.mul zco ZI)) = true
    · rw [if_pos hcapH] at hok; exact absurd hok Bool.false_ne_true
    · rw [if_neg hcapH] at hok
      have ⟨hcap0, hcap1, hcap2, hcap3⟩ := zfG64 hcapH
      have Jk : 2 ^ 93 < 2 ^ 107 := Nat.pow_lt_pow_right (by decide) (by decide)
      have Jm : ZI < 2 ^ 107 := by decide +kernel
      have htop108' : top108 = Nat.shiftLeft (zm 108 17456) (Nat.sub 108 1) := htop108.trans (congrArg₂ Nat.shiftLeft hones108 rfl)
      have htop108M1' : top108M1 = Nat.shiftLeft (zm 108 17455) (Nat.sub 108 1) := htop108M1.trans (congrArg₂ Nat.shiftLeft hones108M1 rfl)
      have Px : ∀ m < 17456, tH0f m ≤ ZI := YU64 (W4 := 108) (by decide) (fun m hm => (JO m hm).trans Jk) (fun _ _ => Jm) htop108' htH0W (Jz64 (by decide) hones108) hcap0
      have Py : ∀ m < 17456, tH1f m ≤ ZI := YU64 (W4 := 108) (by decide) (fun m hm => (JP m hm).trans Jk) (fun _ _ => Jm) htop108' htH1W (Jz64 (by decide) hones108) hcap1
      have Er : ∀ m < 17456, tH2f m ≤ ZI := YU64 (W4 := 108) (by decide) (fun m hm => (Pz m hm).trans Jk) (fun _ _ => Jm) htop108' htH2W (Jz64 (by decide) hones108) hcap2
      have zb5 : ∀ m < 17455, tH3f m ≤ ZI := YU64 (W4 := 108) (by decide) (fun m hm => (FM m hm).trans Jk) (fun _ _ => Jm) htop108M1' htH3W (Jz64 (by decide) hones108M1) hcap3
      refine zcC64 hok fun q0 q1 q2 q3 hq03 hok => ?_
      have honesB0' : ZU = Nat.mul (zm 54 (2 * 17456 + 8)) Ke := honesB0
      have hmaskN54' : zci = Nat.sub (Nat.shiftLeft 1 (Nat.mul 54 (2 * 17456))) 1 := hmaskN54
      have hmask2W' : Yd = Nat.mul (zm 54 (2 * 17456 + 8)) (Nat.sub (Nat.shiftLeft 1 27) 1) := hmask2W
      have hmask2_54' : zcf = Nat.mul (zm 108 17456) (Nat.sub (Nat.shiftLeft 1 54) 1) := zqe.trans (congrArg (Nat.mul · _) hones108)
      have hmaskWinW' : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 (4 * 17456))) 1 := hmaskWinW
      have hqZ := zbA64 (W := 27) (W2 := 54) (W4 := 108) (M4 := 17456) (QE := 16) (s := 4) (Jb := J0_64) (B0 := Ke)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) honesB0' hmaskN54' hmask2_54' hmask108 hidx54
      rw [hqZ] at hq03; simp only [Prod.mk.injEq] at hq03; obtain ⟨hq0, hq1, hq2, hq3⟩ := hq03
      refine zj64 hok fun tHQ0 htHQ0 hok => ?_
      refine zj64 hok fun tHQ1 htHQ1 hok => ?_
      refine zj64 hok fun tHQ2 htHQ2 hok => ?_
      refine zj64 hok fun tHQ3 htHQ3 hok => ?_
      intro idx hlo_i hhi_i zE
      have Qd := F4 lo cnt _ hok idx hlo_i hhi_i
      set a := res.getD idx 0
      have ⟨ha_lt, ha_cop⟩ := (YZ hvu).2.1 idx zE
      have hb1 : JK64 q a = word (2 ^ 8) (zo64 4 1) (count q B (zc 4) 1 a) := by
        have h := IS64 hq ha_lt ha_cop; rw [hs4] at h; exact h
      have hfit1 : ∀ i < zo64 4 1, count q B (zc 4) 1 a i < 2 ^ 8 := fun i hi => by
        have h := Pf64 hq ha_lt (by rw [hs4]; exact hi); rw [hs4] at h; exact h
      have hW4 : zV 4 = 27 := rfl
      rw [hb1, he2.2 idx zE, he3.2 idx zE, he4.2 idx zE, he5.2 idx zE, he6.2 idx zE, hc7.2 idx zE, hW4] at Qd
      rcases hev : UU_hi 4 27 54 108 17456 16 w4 w5 12 16 ZU zci Yd zcf zdN Y4 Qq Qe zdG Qt _ _ _ _ _ _ _ with ⟨okE, ⟨pH0, pH1, pH2, pH3⟩⟩
      rw [hev] at Qd
      cases okE
      · exact absurd Qd Bool.false_ne_true
      · dsimp only at Qd
        obtain ⟨pfH, U8, Fa, Pv, Fb, hpf80, hpfHZ⟩ :=
          zbz_hi (q := q) (s := 4) (a := a) (W := 27) (W2 := 54) (W4 := 108) (M4 := 17456) (M2 := 92508) (P6 := 30836) (QE := 16) (d7 := 13) (B0 := Ke)
            (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hc4 hc5 hw4 (by omega) hw5 hb4 hb5 hb6 hb7 hL4 hL5
            (by decide +kernel) (by decide +kernel) honesB0' hmaskN54' hmask2W' hmask2_54' hmask108 hmaskWinW' JZ J1 hidx54 hmsExp7 hfit1 hev
        simp only [Bool.and_eq_true] at Qd
        obtain ⟨⟨⟨Pp, Pq⟩, El⟩, zbV⟩ := Qd
        have hq75 : ∀ u < 4 * 17456, ZR Ke 4 J0_64 u < 2 ^ 75 := fun u hu => EI64 (by decide +kernel) (by decide) (by decide) (by omega)
        have zdr : 2 ^ 75 < 2 ^ 108 := Nat.pow_lt_pow_right (by decide) (by decide)
        have FI : 2 ^ 80 < 2 ^ 107 := Nat.pow_lt_pow_right (by decide) (by decide)
        have zds : 2 ^ 80 < 2 ^ 108 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hsum94 : ∀ x y, x < 2 ^ 93 → y < 2 ^ 75 → x + y < 2 ^ 107 := fun x y hx hy => by have : 2 ^ 93 + 2 ^ 75 < 2 ^ 107 := (by decide +kernel); omega
        have hH0 := YU64 (W4 := 108) (by decide) (fun m hm => (hpf80 _ (by omega)).trans FI) (fun m hm => hsum94 _ _ (JO m hm) (hq75 _ (by omega))) htop108' Fa (htHQ0.trans (Qw64 htH0W hq1)) Pp
        have hH1 := YU64 (W4 := 108) (by decide) (fun m hm => (hpf80 _ (by omega)).trans FI) (fun m hm => hsum94 _ _ (JP m hm) (hq75 _ (by omega))) htop108' Pv (htHQ1.trans (Qw64 htH1W hq2)) Pq
        have hH2 := YU64 (W4 := 108) (by decide) (fun m hm => (hpf80 _ (by omega)).trans FI) (fun m hm => hsum94 _ _ (Pz m hm) (hq75 _ (by omega))) htop108' Fb (htHQ2.trans (Qw64 htH2W hq3)) El
        have hH3 := YU64 (W4 := 108) (by decide) (fun m hm => (hpf80 (4 * (1 + m)) (by omega)).trans FI) (fun m hm => hsum94 _ _ (FM m hm) (hq75 (4 * (1 + m)) (by omega))) htop108M1'
          (Us64 (M4 := 17456) (QP := 17455) (by decide) (fun m => pfH (4 * m)) (fun m hm => (hpf80 (4 * m) (by omega)).trans zds) U8)
          (htHQ3.trans (Qw64 htH3W (Us64 (M4 := 17456) (QP := 17455) (by decide) (fun m => ZR Ke 4 J0_64 (4 * m)) (fun m hm => (hq75 (4 * m) (by omega)).trans zdr) hq0))) zbV
        let tHAll : ℕ → ℕ := fun k => match k % 4 with | 0 => tH0f (k / 4) | 1 => tH1f (k / 4) | 2 => tH2f (k / 4) | _ => tH3f (k / 4)
        obtain ⟨sHiFn, hs70, hsHiZ, hsIneq⟩ := F3_hi (q := q) (s := 4) (st := 4) (N := zP_64) (a := a)
          (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
          (qH := fun k => ZR Ke 4 J0_64 (k + 1)) (pfH := fun k => pfH (k + 1)) (tH := tHAll)
          (fun k hk => by
            have g := Ud64_hi (s := 4) (j := J0_64 + 4 * (k + 1)) (u := k + 1) (by decide) (by decide) hc4 hc5 hw4 hw5 (by omega) (by dsimp only [zP_64, zD_64] at *; omega) (by intro _; omega) (by intro _; omega) (by omega)
            exact hpfHZ (k + 1) (by dsimp only [zP_64] at hk; omega) (J0_64 + 4 * (k + 1)) (by omega) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2)
          (fun k hk => by
            dsimp only [tHAll]; have hlt4 : k % 4 < 4 := Nat.mod_lt k (by decide); interval_cases hr : k % 4
            · rw [show k + 1 = 4 * (k / 4) + 1 by omega]; exact hH0 (k / 4) (by dsimp only [zP_64] at hk; omega)
            · rw [show k + 1 = 4 * (k / 4) + 2 by omega]; exact hH1 (k / 4) (by dsimp only [zP_64] at hk; omega)
            · rw [show k + 1 = 4 * (k / 4) + 3 by omega]; exact hH2 (k / 4) (by dsimp only [zP_64] at hk; omega)
            · rw [show k + 1 = 4 * (1 + k / 4) by omega]; exact hH3 (k / 4) (by dsimp only [zP_64] at hk; omega))
          (fun k hk => by
            dsimp only [tHAll]; have hlt4 : k % 4 < 4 := Nat.mod_lt k (by decide); interval_cases hr : k % 4
            · exact Px (k / 4) (by dsimp only [zP_64] at hk; omega)
            · exact Py (k / 4) (by dsimp only [zP_64] at hk; omega)
            · exact Er (k / 4) (by dsimp only [zP_64] at hk; omega)
            · exact zb5 (k / 4) (by dsimp only [zP_64] at hk; omega))
        have hsHiBd := EO_hi (by decide) (by decide) hw4.1 hw5.1 hb4 hb5 hb6 hb7 hsHiZ
        have hckHi := EK_hi hq Zu Kr64.property F1_64.property hrb hs70
          (fun k hk => by
            have hkN := hk.trans_le Zu; have h1 := hsIneq k hkN
            have h2 : Zm + zQ64 q * tHAll k ≤ ZT 96 k ZY := by
              dsimp only [tHAll]; have hlt4 : k % 4 < 4 := Nat.mod_lt k (by decide); interval_cases hr : k % 4
              · have := htH0le (k / 4) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 4 * (k / 4) + 0 = k by omega] at this
              · have := htH1le (k / 4) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 4 * (k / 4) + 1 = k by omega] at this
              · have := htH2le (k / 4) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 4 * (k / 4) + 2 = k by omega] at this
              · have := htH3le (k / 4) (by dsimp only [zP_64] at hkN; omega) (by omega); rwa [show 4 * (k / 4) + 3 = k by omega] at this
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _).trans h2)
        rw [hreqHi] at hckHi
        exact grid_upper_sound_st4 hq ha_lt ha_cop rfl hs70 hsHiBd hckHi
  · have hbf := Bool.eq_false_iff.mpr hrb; rw [hbf, Bool.not_false, if_pos rfl] at hok; exact absurd hok Bool.false_ne_true


end GridCheck64

end
