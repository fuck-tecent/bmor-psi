import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.ScanData
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried07

noncomputable section

namespace BaseSieve64
open Finset B6f45 B6f45.Words B6f45.Edges B6f45.Tiles B6f45.TilesChecked B6f45.IntegerBin B6f45.LogShort B6f45.AtomTuples B6f45.BinTransfer B6f45.CoarseShort B6f45.Center B6f45.ShiftPack B6f45.WheelSheets B6f45.FoldCore B6f45.EdgeTable B6f45.BaseSieve
open ScanData64

theorem VC6 {w v x y:ℕ} (hx:x < 2^w) (hy:y < 2^v) : x + (y <<< w) < 2^(w+v) := by
  rw [Nat.shiftLeft_eq, pow_add, Nat.mul_comm (2^w)]
  calc x + y*2^w < 2^w + y*2^w := Nat.add_lt_add_right hx _
    _ = (y+1)*2^w := by ring
    _ ≤ 2^v*2^w := Nat.mul_le_mul_right _ hy

theorem zz6 {w x y:ℕ} (hx:x < 2^w) : (x + (y <<< w)) % 2^w = x ∧ (x + (y <<< w)) >>> w = y := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem Zk6 (x a b:ℕ) : x >>> (a+b) = (x >>> a) >>> b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]

theorem zv6 {q w s z:ℕ} (hq:0 < q) (hw:8*q ≤ w) : zn q s z < 2^w := by
  unfold zn; simp only [ZN, Zh, Kc, ZP, Nat.one_shiftLeft]
  have Qo:0 < 2^(8*q) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  exact (Nat.mod_lt _ Qo).trans_le ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hw))

theorem IH6 (v k:ℕ) : Nat.land v (Nat.sub (Nat.shiftLeft 1 k) 1) = v % 2^k := by
  simp only [ZN, ZP, Qy, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem FP6 (v:ℕ) : Nat.land v 4294967295 = v % 2^32 := IH6 v 32

theorem Fp6 {nL nR:ℕ} (a:ℕ → ℕ) (ha:∀ i < nL+nR, a i < 2^32) :
    word (2^32) (nL+nR) a % 2^(32*nL) = word (2^32) nL a ∧
    word (2^32) (nL+nR) a >>> (32*nL) = word (2^32) nR (fun j => a (nL+j)) := by
  rw [Words.split (2^32) nL nR, pow_mul, Nat.shiftRight_eq_div_pow, pow_mul]
  have hlo := QD (2^32) nL a (Nat.two_pow_pos 32) (fun i hi => ha i (by omega))
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo],
         by rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos 32)), Nat.div_eq_of_lt hlo, Nat.zero_add]⟩

theorem FH6 {n:ℕ} (a:ℕ → ℕ) (ha:∀ i < n, a i < 2^32) (hn:0 < n) :
    word (2^32) n a % 2^32 = a 0 := by
  simpa only [ZT, Nat.mul_zero, Nat.shiftRight_zero] using Kp 32 n a ha hn

theorem zqK6 (v:ℕ) : Nat.land v zfA.val = v % 2^3072 := by rw [zfA.property]; exact IH6 v 3072
theorem zi2_6 (v:ℕ) : Nat.land v zdO.val = v % 2^1024 := by rw [zdO.property]; exact IH6 v 1024

noncomputable def W1 (s z:ℕ) : ℕ := Qn z fun z => (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 72))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 84))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 576))
theorem W1_eq (s z:ℕ) : W1 s z = (zn 72 s z + (zn 84 s z <<< 576)) := by unfold W1; rw [VN]; rfl
theorem W1_zero (s:ℕ) : W1 s 0 = 0 := by
  rw [W1_eq]; simp only [zn, ZP, Kc, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_add]
theorem W1_lt (s z:ℕ) : W1 s z < 2^4096 := by
  rw [W1_eq]
  have h_0 : zn 72 s z < 2^576 := zv6 (by decide) (by decide)
  have h_1 : zn 84 s z < 2^3520 := zv6 (by decide) (by decide)
  rw [show (4096:ℕ) = (576 + 3520) by decide]
  exact (VC6 h_0 h_1)
theorem W1_ext_72 (s z:ℕ) : (W1 s z >>> 0) % 2^576 = zn 72 s z := by
  rw [W1_eq]
  have h_0 : zn 72 s z < 2^576 := zv6 (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz6 h_0).1
theorem W1_ext_84 (s z:ℕ) : (W1 s z >>> 576) % 2^672 = zn 84 s z := by
  rw [W1_eq]
  have h_0 : zn 72 s z < 2^576 := zv6 (by decide) (by decide)
  have h_1 : zn 84 s z < 2^672 := zv6 (by decide) (by decide)
  rw [(zz6 h_0).2]
  exact Nat.mod_eq_of_lt h_1

noncomputable def W2a (s z:ℕ) : ℕ := Qn z fun z => (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 68))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 75))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 76))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 80))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 88))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 96))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 704)) 640)) 608)) 600)) 544))
theorem W2a_eq (s z:ℕ) : W2a s z = (zn 68 s z + ((zn 75 s z + ((zn 76 s z + ((zn 80 s z + ((zn 88 s z + (zn 96 s z <<< 704)) <<< 640)) <<< 608)) <<< 600)) <<< 544)) := by unfold W2a; rw [VN]; rfl
theorem W2a_zero (s:ℕ) : W2a s 0 = 0 := by
  rw [W2a_eq]; simp only [zn, ZP, Kc, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_add]
theorem W2a_lt (s z:ℕ) : W2a s z < 2^4096 := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  have h_1 : zn 75 s z < 2^600 := zv6 (by decide) (by decide)
  have h_2 : zn 76 s z < 2^608 := zv6 (by decide) (by decide)
  have h_3 : zn 80 s z < 2^640 := zv6 (by decide) (by decide)
  have h_4 : zn 88 s z < 2^704 := zv6 (by decide) (by decide)
  have h_5 : zn 96 s z < 2^1000 := zv6 (by decide) (by decide)
  rw [show (4096:ℕ) = (544 + (600 + (608 + (640 + (704 + 1000))))) by decide]
  exact (VC6 h_0 (VC6 h_1 (VC6 h_2 (VC6 h_3 (VC6 h_4 h_5)))))
theorem W2a_ext_68 (s z:ℕ) : (W2a s z >>> 0) % 2^544 = zn 68 s z := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz6 h_0).1
theorem W2a_ext_75 (s z:ℕ) : (W2a s z >>> 544) % 2^600 = zn 75 s z := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  have h_1 : zn 75 s z < 2^600 := zv6 (by decide) (by decide)
  rw [(zz6 h_0).2]
  exact (zz6 h_1).1
theorem W2a_ext_76 (s z:ℕ) : (W2a s z >>> 1144) % 2^608 = zn 76 s z := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  have h_1 : zn 75 s z < 2^600 := zv6 (by decide) (by decide)
  have h_2 : zn 76 s z < 2^608 := zv6 (by decide) (by decide)
  rw [show (1144:ℕ) = (544 + 600) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [(zz6 h_1).2]
  exact (zz6 h_2).1
theorem W2a_ext_80 (s z:ℕ) : (W2a s z >>> 1752) % 2^640 = zn 80 s z := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  have h_1 : zn 75 s z < 2^600 := zv6 (by decide) (by decide)
  have h_2 : zn 76 s z < 2^608 := zv6 (by decide) (by decide)
  have h_3 : zn 80 s z < 2^640 := zv6 (by decide) (by decide)
  rw [show (1752:ℕ) = (544 + (600 + 608)) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [(zz6 h_2).2]
  exact (zz6 h_3).1
theorem W2a_ext_88 (s z:ℕ) : (W2a s z >>> 2392) % 2^704 = zn 88 s z := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  have h_1 : zn 75 s z < 2^600 := zv6 (by decide) (by decide)
  have h_2 : zn 76 s z < 2^608 := zv6 (by decide) (by decide)
  have h_3 : zn 80 s z < 2^640 := zv6 (by decide) (by decide)
  have h_4 : zn 88 s z < 2^704 := zv6 (by decide) (by decide)
  rw [show (2392:ℕ) = (544 + (600 + (608 + 640))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [(zz6 h_3).2]
  exact (zz6 h_4).1
theorem W2a_ext_96 (s z:ℕ) : (W2a s z >>> 3096) % 2^768 = zn 96 s z := by
  rw [W2a_eq]
  have h_0 : zn 68 s z < 2^544 := zv6 (by decide) (by decide)
  have h_1 : zn 75 s z < 2^600 := zv6 (by decide) (by decide)
  have h_2 : zn 76 s z < 2^608 := zv6 (by decide) (by decide)
  have h_3 : zn 80 s z < 2^640 := zv6 (by decide) (by decide)
  have h_4 : zn 88 s z < 2^704 := zv6 (by decide) (by decide)
  have h_5 : zn 96 s z < 2^768 := zv6 (by decide) (by decide)
  rw [show (3096:ℕ) = (544 + (600 + (608 + (640 + 704)))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [Zk6, (zz6 h_3).2]
  rw [(zz6 h_4).2]
  exact Nat.mod_eq_of_lt h_5

noncomputable def W2b (s z:ℕ) : ℕ := Qn z fun z => (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 69))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 92))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 100))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 104))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 105))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 832)) 800)) 736)) 552))
theorem W2b_eq (s z:ℕ) : W2b s z = (zn 69 s z + ((zn 92 s z + ((zn 100 s z + ((zn 104 s z + (zn 105 s z <<< 832)) <<< 800)) <<< 736)) <<< 552)) := by unfold W2b; rw [VN]; rfl
theorem W2b_zero (s:ℕ) : W2b s 0 = 0 := by
  rw [W2b_eq]; simp only [zn, ZP, Kc, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_add]
theorem W2b_lt (s z:ℕ) : W2b s z < 2^4096 := by
  rw [W2b_eq]
  have h_0 : zn 69 s z < 2^552 := zv6 (by decide) (by decide)
  have h_1 : zn 92 s z < 2^736 := zv6 (by decide) (by decide)
  have h_2 : zn 100 s z < 2^800 := zv6 (by decide) (by decide)
  have h_3 : zn 104 s z < 2^832 := zv6 (by decide) (by decide)
  have h_4 : zn 105 s z < 2^1176 := zv6 (by decide) (by decide)
  rw [show (4096:ℕ) = (552 + (736 + (800 + (832 + 1176)))) by decide]
  exact (VC6 h_0 (VC6 h_1 (VC6 h_2 (VC6 h_3 h_4))))
theorem W2b_ext_69 (s z:ℕ) : (W2b s z >>> 0) % 2^552 = zn 69 s z := by
  rw [W2b_eq]
  have h_0 : zn 69 s z < 2^552 := zv6 (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz6 h_0).1
theorem W2b_ext_92 (s z:ℕ) : (W2b s z >>> 552) % 2^736 = zn 92 s z := by
  rw [W2b_eq]
  have h_0 : zn 69 s z < 2^552 := zv6 (by decide) (by decide)
  have h_1 : zn 92 s z < 2^736 := zv6 (by decide) (by decide)
  rw [(zz6 h_0).2]
  exact (zz6 h_1).1
theorem W2b_ext_100 (s z:ℕ) : (W2b s z >>> 1288) % 2^800 = zn 100 s z := by
  rw [W2b_eq]
  have h_0 : zn 69 s z < 2^552 := zv6 (by decide) (by decide)
  have h_1 : zn 92 s z < 2^736 := zv6 (by decide) (by decide)
  have h_2 : zn 100 s z < 2^800 := zv6 (by decide) (by decide)
  rw [show (1288:ℕ) = (552 + 736) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [(zz6 h_1).2]
  exact (zz6 h_2).1
theorem W2b_ext_104 (s z:ℕ) : (W2b s z >>> 2088) % 2^832 = zn 104 s z := by
  rw [W2b_eq]
  have h_0 : zn 69 s z < 2^552 := zv6 (by decide) (by decide)
  have h_1 : zn 92 s z < 2^736 := zv6 (by decide) (by decide)
  have h_2 : zn 100 s z < 2^800 := zv6 (by decide) (by decide)
  have h_3 : zn 104 s z < 2^832 := zv6 (by decide) (by decide)
  rw [show (2088:ℕ) = (552 + (736 + 800)) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [(zz6 h_2).2]
  exact (zz6 h_3).1
theorem W2b_ext_105 (s z:ℕ) : (W2b s z >>> 2920) % 2^840 = zn 105 s z := by
  rw [W2b_eq]
  have h_0 : zn 69 s z < 2^552 := zv6 (by decide) (by decide)
  have h_1 : zn 92 s z < 2^736 := zv6 (by decide) (by decide)
  have h_2 : zn 100 s z < 2^800 := zv6 (by decide) (by decide)
  have h_3 : zn 104 s z < 2^832 := zv6 (by decide) (by decide)
  have h_4 : zn 105 s z < 2^840 := zv6 (by decide) (by decide)
  rw [show (2920:ℕ) = (552 + (736 + (800 + 832))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [(zz6 h_3).2]
  exact Nat.mod_eq_of_lt h_4

noncomputable def W4a (s z:ℕ) : ℕ := Qn z fun z => (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 79))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 81))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 91))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 93))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 103))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 744)) 728)) 648)) 632))
theorem W4a_eq (s z:ℕ) : W4a s z = (zn 79 s z + ((zn 81 s z + ((zn 91 s z + ((zn 93 s z + (zn 103 s z <<< 744)) <<< 728)) <<< 648)) <<< 632)) := by unfold W4a; rw [VN]; rfl
theorem W4a_zero (s:ℕ) : W4a s 0 = 0 := by
  rw [W4a_eq]; simp only [zn, ZP, Kc, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_add]
theorem W4a_lt (s z:ℕ) : W4a s z < 2^4096 := by
  rw [W4a_eq]
  have h_0 : zn 79 s z < 2^632 := zv6 (by decide) (by decide)
  have h_1 : zn 81 s z < 2^648 := zv6 (by decide) (by decide)
  have h_2 : zn 91 s z < 2^728 := zv6 (by decide) (by decide)
  have h_3 : zn 93 s z < 2^744 := zv6 (by decide) (by decide)
  have h_4 : zn 103 s z < 2^1344 := zv6 (by decide) (by decide)
  rw [show (4096:ℕ) = (632 + (648 + (728 + (744 + 1344)))) by decide]
  exact (VC6 h_0 (VC6 h_1 (VC6 h_2 (VC6 h_3 h_4))))
theorem W4a_ext_79 (s z:ℕ) : (W4a s z >>> 0) % 2^632 = zn 79 s z := by
  rw [W4a_eq]
  have h_0 : zn 79 s z < 2^632 := zv6 (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz6 h_0).1
theorem W4a_ext_81 (s z:ℕ) : (W4a s z >>> 632) % 2^648 = zn 81 s z := by
  rw [W4a_eq]
  have h_0 : zn 79 s z < 2^632 := zv6 (by decide) (by decide)
  have h_1 : zn 81 s z < 2^648 := zv6 (by decide) (by decide)
  rw [(zz6 h_0).2]
  exact (zz6 h_1).1
theorem W4a_ext_91 (s z:ℕ) : (W4a s z >>> 1280) % 2^728 = zn 91 s z := by
  rw [W4a_eq]
  have h_0 : zn 79 s z < 2^632 := zv6 (by decide) (by decide)
  have h_1 : zn 81 s z < 2^648 := zv6 (by decide) (by decide)
  have h_2 : zn 91 s z < 2^728 := zv6 (by decide) (by decide)
  rw [show (1280:ℕ) = (632 + 648) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [(zz6 h_1).2]
  exact (zz6 h_2).1
theorem W4a_ext_93 (s z:ℕ) : (W4a s z >>> 2008) % 2^744 = zn 93 s z := by
  rw [W4a_eq]
  have h_0 : zn 79 s z < 2^632 := zv6 (by decide) (by decide)
  have h_1 : zn 81 s z < 2^648 := zv6 (by decide) (by decide)
  have h_2 : zn 91 s z < 2^728 := zv6 (by decide) (by decide)
  have h_3 : zn 93 s z < 2^744 := zv6 (by decide) (by decide)
  rw [show (2008:ℕ) = (632 + (648 + 728)) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [(zz6 h_2).2]
  exact (zz6 h_3).1
theorem W4a_ext_103 (s z:ℕ) : (W4a s z >>> 2752) % 2^824 = zn 103 s z := by
  rw [W4a_eq]
  have h_0 : zn 79 s z < 2^632 := zv6 (by decide) (by decide)
  have h_1 : zn 81 s z < 2^648 := zv6 (by decide) (by decide)
  have h_2 : zn 91 s z < 2^728 := zv6 (by decide) (by decide)
  have h_3 : zn 93 s z < 2^744 := zv6 (by decide) (by decide)
  have h_4 : zn 103 s z < 2^824 := zv6 (by decide) (by decide)
  rw [show (2752:ℕ) = (632 + (648 + (728 + 744))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [(zz6 h_3).2]
  exact Nat.mod_eq_of_lt h_4

noncomputable def W4b (s z:ℕ) : ℕ := Qn z fun z => (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 77))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 83))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 89))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 95))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 101))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 760)) 712)) 664)) 616))
theorem W4b_eq (s z:ℕ) : W4b s z = (zn 77 s z + ((zn 83 s z + ((zn 89 s z + ((zn 95 s z + (zn 101 s z <<< 760)) <<< 712)) <<< 664)) <<< 616)) := by unfold W4b; rw [VN]; rfl
theorem W4b_zero (s:ℕ) : W4b s 0 = 0 := by
  rw [W4b_eq]; simp only [zn, ZP, Kc, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_add]
theorem W4b_lt (s z:ℕ) : W4b s z < 2^4096 := by
  rw [W4b_eq]
  have h_0 : zn 77 s z < 2^616 := zv6 (by decide) (by decide)
  have h_1 : zn 83 s z < 2^664 := zv6 (by decide) (by decide)
  have h_2 : zn 89 s z < 2^712 := zv6 (by decide) (by decide)
  have h_3 : zn 95 s z < 2^760 := zv6 (by decide) (by decide)
  have h_4 : zn 101 s z < 2^1344 := zv6 (by decide) (by decide)
  rw [show (4096:ℕ) = (616 + (664 + (712 + (760 + 1344)))) by decide]
  exact (VC6 h_0 (VC6 h_1 (VC6 h_2 (VC6 h_3 h_4))))
theorem W4b_ext_77 (s z:ℕ) : (W4b s z >>> 0) % 2^616 = zn 77 s z := by
  rw [W4b_eq]
  have h_0 : zn 77 s z < 2^616 := zv6 (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz6 h_0).1
theorem W4b_ext_83 (s z:ℕ) : (W4b s z >>> 616) % 2^664 = zn 83 s z := by
  rw [W4b_eq]
  have h_0 : zn 77 s z < 2^616 := zv6 (by decide) (by decide)
  have h_1 : zn 83 s z < 2^664 := zv6 (by decide) (by decide)
  rw [(zz6 h_0).2]
  exact (zz6 h_1).1
theorem W4b_ext_89 (s z:ℕ) : (W4b s z >>> 1280) % 2^712 = zn 89 s z := by
  rw [W4b_eq]
  have h_0 : zn 77 s z < 2^616 := zv6 (by decide) (by decide)
  have h_1 : zn 83 s z < 2^664 := zv6 (by decide) (by decide)
  have h_2 : zn 89 s z < 2^712 := zv6 (by decide) (by decide)
  rw [show (1280:ℕ) = (616 + 664) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [(zz6 h_1).2]
  exact (zz6 h_2).1
theorem W4b_ext_95 (s z:ℕ) : (W4b s z >>> 1992) % 2^760 = zn 95 s z := by
  rw [W4b_eq]
  have h_0 : zn 77 s z < 2^616 := zv6 (by decide) (by decide)
  have h_1 : zn 83 s z < 2^664 := zv6 (by decide) (by decide)
  have h_2 : zn 89 s z < 2^712 := zv6 (by decide) (by decide)
  have h_3 : zn 95 s z < 2^760 := zv6 (by decide) (by decide)
  rw [show (1992:ℕ) = (616 + (664 + 712)) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [(zz6 h_2).2]
  exact (zz6 h_3).1
theorem W4b_ext_101 (s z:ℕ) : (W4b s z >>> 2752) % 2^808 = zn 101 s z := by
  rw [W4b_eq]
  have h_0 : zn 77 s z < 2^616 := zv6 (by decide) (by decide)
  have h_1 : zn 83 s z < 2^664 := zv6 (by decide) (by decide)
  have h_2 : zn 89 s z < 2^712 := zv6 (by decide) (by decide)
  have h_3 : zn 95 s z < 2^760 := zv6 (by decide) (by decide)
  have h_4 : zn 101 s z < 2^808 := zv6 (by decide) (by decide)
  rw [show (2752:ℕ) = (616 + (664 + (712 + 760))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [(zz6 h_3).2]
  exact Nat.mod_eq_of_lt h_4

noncomputable def W4c (s z:ℕ) : ℕ := Qn z fun z => (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 71))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 73))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 85))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 87))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 97))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 99))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 776)) 696)) 680)) 584)) 568))
theorem W4c_eq (s z:ℕ) : W4c s z = (zn 71 s z + ((zn 73 s z + ((zn 85 s z + ((zn 87 s z + ((zn 97 s z + (zn 99 s z <<< 776)) <<< 696)) <<< 680)) <<< 584)) <<< 568)) := by unfold W4c; rw [VN]; rfl
theorem W4c_zero (s:ℕ) : W4c s 0 = 0 := by
  rw [W4c_eq]; simp only [zn, ZP, Kc, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_add]
theorem W4c_lt (s z:ℕ) : W4c s z < 2^4096 := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  have h_1 : zn 73 s z < 2^584 := zv6 (by decide) (by decide)
  have h_2 : zn 85 s z < 2^680 := zv6 (by decide) (by decide)
  have h_3 : zn 87 s z < 2^696 := zv6 (by decide) (by decide)
  have h_4 : zn 97 s z < 2^776 := zv6 (by decide) (by decide)
  have h_5 : zn 99 s z < 2^792 := zv6 (by decide) (by decide)
  rw [show (4096:ℕ) = (568 + (584 + (680 + (696 + (776 + 792))))) by decide]
  exact (VC6 h_0 (VC6 h_1 (VC6 h_2 (VC6 h_3 (VC6 h_4 h_5)))))
theorem W4c_ext_71 (s z:ℕ) : (W4c s z >>> 0) % 2^568 = zn 71 s z := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz6 h_0).1
theorem W4c_ext_73 (s z:ℕ) : (W4c s z >>> 568) % 2^584 = zn 73 s z := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  have h_1 : zn 73 s z < 2^584 := zv6 (by decide) (by decide)
  rw [(zz6 h_0).2]
  exact (zz6 h_1).1
theorem W4c_ext_85 (s z:ℕ) : (W4c s z >>> 1152) % 2^680 = zn 85 s z := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  have h_1 : zn 73 s z < 2^584 := zv6 (by decide) (by decide)
  have h_2 : zn 85 s z < 2^680 := zv6 (by decide) (by decide)
  rw [show (1152:ℕ) = (568 + 584) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [(zz6 h_1).2]
  exact (zz6 h_2).1
theorem W4c_ext_87 (s z:ℕ) : (W4c s z >>> 1832) % 2^696 = zn 87 s z := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  have h_1 : zn 73 s z < 2^584 := zv6 (by decide) (by decide)
  have h_2 : zn 85 s z < 2^680 := zv6 (by decide) (by decide)
  have h_3 : zn 87 s z < 2^696 := zv6 (by decide) (by decide)
  rw [show (1832:ℕ) = (568 + (584 + 680)) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [(zz6 h_2).2]
  exact (zz6 h_3).1
theorem W4c_ext_97 (s z:ℕ) : (W4c s z >>> 2528) % 2^776 = zn 97 s z := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  have h_1 : zn 73 s z < 2^584 := zv6 (by decide) (by decide)
  have h_2 : zn 85 s z < 2^680 := zv6 (by decide) (by decide)
  have h_3 : zn 87 s z < 2^696 := zv6 (by decide) (by decide)
  have h_4 : zn 97 s z < 2^776 := zv6 (by decide) (by decide)
  rw [show (2528:ℕ) = (568 + (584 + (680 + 696))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [(zz6 h_3).2]
  exact (zz6 h_4).1
theorem W4c_ext_99 (s z:ℕ) : (W4c s z >>> 3304) % 2^792 = zn 99 s z := by
  rw [W4c_eq]
  have h_0 : zn 71 s z < 2^568 := zv6 (by decide) (by decide)
  have h_1 : zn 73 s z < 2^584 := zv6 (by decide) (by decide)
  have h_2 : zn 85 s z < 2^680 := zv6 (by decide) (by decide)
  have h_3 : zn 87 s z < 2^696 := zv6 (by decide) (by decide)
  have h_4 : zn 97 s z < 2^776 := zv6 (by decide) (by decide)
  have h_5 : zn 99 s z < 2^792 := zv6 (by decide) (by decide)
  rw [show (3304:ℕ) = (568 + (584 + (680 + (696 + 776)))) by decide]
  rw [Zk6, (zz6 h_0).2]
  rw [Zk6, (zz6 h_1).2]
  rw [Zk6, (zz6 h_2).2]
  rw [Zk6, (zz6 h_3).2]
  rw [(zz6 h_4).2]
  exact Nat.mod_eq_of_lt h_5

structure S6 where
  w1 : ℕ
  w2a : ℕ
  w2b : ℕ
  w4a : ℕ
  w4b : ℕ
  w4c : ℕ

noncomputable def S6.zero : S6 := ⟨0, 0, 0, 0, 0, 0⟩

theorem S6_eta {α : Sort _} (s : S6) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    S6.casesOn s f = f s.w1 s.w2a s.w2b s.w4a s.w4b s.w4c := by cases s; rfl

noncomputable def JU6 : ℕ → ℕ → ℕ → ℕ → S6
  | 0, s0, _, z => if Nat.beq z 0 then S6.zero else ⟨W1 s0 z, 0, 0, 0, 0, 0⟩
  | 1, s0, eW, z =>
    if Nat.beq z 0 then S6.zero else
    Qn (Nat.add (Nat.land (Nat.shiftRight eW 32) 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    let w1L := if Nat.beq zL 0 then 0 else W1 s0 zL
    let w1R := if Nat.beq zR 0 then 0 else W1 mid zR
    ⟨Nat.add w1L (Nat.shiftLeft w1R 4096), W2a s0 z, W2b s0 z, 0, 0, 0⟩
  | 2, s0, eW, z =>
    if Nat.beq z 0 then S6.zero else
    Qn (Nat.shiftRight eW 64) fun eR =>
    Qn (Nat.add (Nat.land eR 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    S6.casesOn (JU6 1 s0 (Nat.land eW (Nat.sub (Nat.shiftLeft 1 64) 1)) zL) fun w1L w2aL w2bL _ _ _ =>
    S6.casesOn (JU6 1 mid eR zR) fun w1R w2aR w2bR _ _ _ =>
    ⟨Nat.add w1L (Nat.shiftLeft w1R 8192),
     Nat.add w2aL (Nat.shiftLeft w2aR 4096),
     Nat.add w2bL (Nat.shiftLeft w2bR 4096),
     W4a s0 z, W4b s0 z, W4c s0 z⟩
  | d+3, s0, eW, z =>
    if Nat.beq z 0 then S6.zero else
    Qn (Nat.shiftLeft 1 (Nat.add d 2)) fun n =>
    Qn (Nat.mul 32 n) fun ebits =>
    Qn (Nat.shiftRight eW ebits) fun eR =>
    Qn (Nat.add (Nat.land eR 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    S6.casesOn (JU6 (Nat.add d 2) s0 (Nat.land eW (Nat.sub (Nat.shiftLeft 1 ebits) 1)) zL) fun w1L w2aL w2bL w4aL w4bL w4cL =>
    S6.casesOn (JU6 (Nat.add d 2) mid eR zR) fun w1R w2aR w2bR w4aR w4bR w4cR =>
    ⟨Nat.add w1L (Nat.shiftLeft w1R (Nat.mul 4096 n)),
     Nat.add w2aL (Nat.shiftLeft w2aR (Nat.mul 2048 n)),
     Nat.add w2bL (Nat.shiftLeft w2bR (Nat.mul 2048 n)),
     Nat.add w4aL (Nat.shiftLeft w4aR (Nat.mul 1024 n)),
     Nat.add w4bL (Nat.shiftLeft w4bR (Nat.mul 1024 n)),
     Nat.add w4cL (Nat.shiftLeft w4cR (Nat.mul 1024 n))⟩

theorem zfI6 : ∀ d (a:ℕ → ℕ),
    (∀ i < 2^d, a i < 2^32) →
    (∀ i j, i ≤ j → j ≤ 2^d → a i ≤ a j) →
    let res := JU6 d (a 0 + 1) (word (2^32) (2^d) a) (Z1 (a 0 + 1) (a (2^d) - a 0))
    res.w1 = word (2^4096) (2^d) (fun i => W1 (a i + 1) (Z1 (a i + 1) (a (i+1) - a i))) ∧
    (1 ≤ d → res.w2a = word (2^4096) (2^(d-1)) (fun i => W2a (a (2*i)+1) (Z1 (a (2*i)+1) (a (2*i+2) - a (2*i))))) ∧
    (1 ≤ d → res.w2b = word (2^4096) (2^(d-1)) (fun i => W2b (a (2*i)+1) (Z1 (a (2*i)+1) (a (2*i+2) - a (2*i))))) ∧
    (2 ≤ d → res.w4a = word (2^4096) (2^(d-2)) (fun i => W4a (a (4*i)+1) (Z1 (a (4*i)+1) (a (4*i+4) - a (4*i))))) ∧
    (2 ≤ d → res.w4b = word (2^4096) (2^(d-2)) (fun i => W4b (a (4*i)+1) (Z1 (a (4*i)+1) (a (4*i+4) - a (4*i))))) ∧
    (2 ≤ d → res.w4c = word (2^4096) (2^(d-2)) (fun i => W4c (a (4*i)+1) (Z1 (a (4*i)+1) (a (4*i+4) - a (4*i))))) := by
  intro d
  induction d with
  | zero =>
    intro a _ _; dsimp only; unfold JU6
    refine ⟨?_, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
    by_cases hz : Z1 (a 0 + 1) (a 1 - a 0) = 0
    · have hbt : Nat.beq (Z1 (a 0 + 1) (a 1 - a 0)) 0 = true := by rw [hz]; rfl
      rw [show (2^0:ℕ) = 1 by decide, hbt, if_pos rfl]; simp [S6.zero, word, hz, W1_zero]
    · have hbf : Nat.beq (Z1 (a 0 + 1) (a 1 - a 0)) 0 = false := Bool.eq_false_iff.mpr (fun h => hz (Nat.eq_of_beq_eq_true h))
      rw [show (2^0:ℕ) = 1 by decide, hbf, if_neg Bool.false_ne_true]; simp [word]
  | succ d ih =>
    cases d with
    | zero =>
      intro a ha hmon; dsimp only; unfold JU6
      have h01 := hmon 0 1 (by decide) (by decide)
      have h12 := hmon 1 2 (by decide) (by decide)
      have hlen : a 2 - a 0 = (a 1 - a 0) + (a 2 - a 1) := by omega
      have hss := za6 (a 0 + 1) (a 1 - a 0) (a 2 - a 1)
      rw [show a 0 + 1 + (a 1 - a 0) = a 1 + 1 by omega] at hss
      by_cases hz : Z1 (a 0 + 1) (a 2 - a 0) = 0
      · have hbt : Nat.beq (Z1 (a 0 + 1) (a 2 - a 0)) 0 = true := by rw [hz]; rfl
        rw [show (2^1:ℕ) = 2 by decide, hbt, if_pos rfl]
        have hzL : Z1 (a 0 + 1) (a 1 - a 0) = 0 := by rw [← hss.1, ← hlen, hz, Nat.zero_mod]
        have hzR : Z1 (a 1 + 1) (a 2 - a 1) = 0 := by rw [← hss.2, ← hlen, hz, Nat.zero_shiftRight]
        refine ⟨?_, fun _ => ?_, fun _ => ?_, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · simp [S6.zero, word, Finset.sum_range_succ, hzL, hzR, W1_zero]
        · simp [S6.zero, word, hz, W2a_zero]
        · simp [S6.zero, word, hz, W2b_zero]
      · have hbf : Nat.beq (Z1 (a 0 + 1) (a 2 - a 0)) 0 = false := Bool.eq_false_iff.mpr (fun h => hz (Nat.eq_of_beq_eq_true h))
        rw [show (2^1:ℕ) = 2 by decide, hbf, if_neg Bool.false_ne_true]
        simp only [VN, FP6, IH6]
        simp only [Zg, ZN, Zh, ZP, Qv]
        have hmid : (word (2^32) 2 a >>> 32) % 2^32 = a 1 := by
          have hsp := (Fp6 (nL:=1) (nR:=1) a (by simpa using ha)).2
          rw [show 32*1 = 32 by decide] at hsp
          rw [hsp, FH6 _ (fun i hi => ha (1+i) (by omega)) (by decide)]
        rw [hmid, show 8*(a 1+1 - (a 0+1)) = 8*(a 1 - a 0) by omega, hlen, hss.1, hss.2]
        have hfb (s0 z0:ℕ) : (if Nat.beq z0 0 = true then 0 else W1 s0 z0) = W1 s0 z0 := by
          by_cases h0 : z0 = 0
          · subst h0; simp [W1_zero]
          · have : Nat.beq z0 0 = false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
            rw [this, if_neg Bool.false_ne_true]
        rw [hfb, hfb]
        refine ⟨?_, fun _ => ?_, fun _ => ?_, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, pow_one, Nat.mul_one, Nat.shiftLeft_eq]
        · simp only [show 1 - 1 = 0 by decide, pow_zero, word, Finset.sum_range_one, pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add, hlen]
        · simp only [show 1 - 1 = 0 by decide, pow_zero, word, Finset.sum_range_one, pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add, hlen]
    | succ d' =>
      cases d' with
      | zero =>
        intro a ha hmon; dsimp only; unfold JU6
        have h02 := hmon 0 2 (by decide) (by decide)
        have h24 := hmon 2 4 (by decide) (by decide)
        have hlen : a 4 - a 0 = (a 2 - a 0) + (a 4 - a 2) := by omega
        have hss := za6 (a 0 + 1) (a 2 - a 0) (a 4 - a 2)
        rw [show a 0 + 1 + (a 2 - a 0) = a 2 + 1 by omega] at hss
        have hsp := Fp6 (nL:=2) (nR:=2) a (by simpa using ha)
        have hL := ih a (fun i hi => ha i (by omega)) (fun i j h1 h2 => hmon i j h1 (by omega))
        have hR := ih (fun i => a (2+i)) (fun i hi => ha (2+i) (by omega)) (fun i j h1 h2 => hmon (2+i) (2+j) (by omega) (by omega))
        rw [show (2^1:ℕ) = 2 by decide] at hL hR
        rw [Nat.add_zero, show 2+2 = 4 by decide] at hR
        by_cases hz : Z1 (a 0 + 1) (a 4 - a 0) = 0
        · have hbt : Nat.beq (Z1 (a 0 + 1) (a 4 - a 0)) 0 = true := by rw [hz]; rfl
          rw [show (2^2:ℕ) = 4 by decide, hbt, if_pos rfl]
          have hzL : Z1 (a 0 + 1) (a 2 - a 0) = 0 := by rw [← hss.1, ← hlen, hz, Nat.zero_mod]
          have hzR : Z1 (a 2 + 1) (a 4 - a 2) = 0 := by rw [← hss.2, ← hlen, hz, Nat.zero_shiftRight]
          have hp0 (s0 e0:ℕ) : JU6 1 s0 e0 0 = S6.zero := rfl
          rw [hzL, hp0] at hL; rw [hzR, hp0] at hR
          have h2L_a := hL.2.1 (by decide); have h2R_a := hR.2.1 (by decide)
          have h2L_b := hL.2.2.1 (by decide); have h2R_b := hR.2.2.1 (by decide)
          rw [show (2^(0+1-1):ℕ) = 1 by decide] at h2L_a h2L_b h2R_a h2R_b
          refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · rw [show (4:ℕ) = 2+2 by decide, Words.split (2^4096) 2 2, ← hL.1]
            have hr : word (2^4096) 2 (fun j => W1 (a (2+j)+1) (Z1 (a (2+j)+1) (a (2+j+1) - a (2+j)))) = 0 :=
              (sum_congr rfl fun j _ => by dsimp only; rw [Nat.add_assoc]).trans hR.1.symm
            rw [hr, Nat.mul_zero, Nat.add_zero]
          · rw [show 2-1 = 1 by decide, show (2^1:ℕ) = 1+1 by decide, Words.split (2^4096) 1 1, ← h2L_a]
            have hr : word (2^4096) 1 (fun j => W2a (a (2*(1+j))+1) (Z1 (a (2*(1+j))+1) (a (2*(1+j)+2) - a (2*(1+j))))) = 0 :=
              (sum_congr rfl fun j _ => by dsimp only; rw [show 2*(1+j) = 2+2*j by ring, show 2+2*j+2 = 2+(2*j+2) by ring]).trans h2R_a.symm
            rw [hr, Nat.mul_zero, Nat.add_zero]
          · rw [show 2-1 = 1 by decide, show (2^1:ℕ) = 1+1 by decide, Words.split (2^4096) 1 1, ← h2L_b]
            have hr : word (2^4096) 1 (fun j => W2b (a (2*(1+j))+1) (Z1 (a (2*(1+j))+1) (a (2*(1+j)+2) - a (2*(1+j))))) = 0 :=
              (sum_congr rfl fun j _ => by dsimp only; rw [show 2*(1+j) = 2+2*j by ring, show 2+2*j+2 = 2+(2*j+2) by ring]).trans h2R_b.symm
            rw [hr, Nat.mul_zero, Nat.add_zero]
          · simp [S6.zero, word, hz, W4a_zero]
          · simp [S6.zero, word, hz, W4b_zero]
          · simp [S6.zero, word, hz, W4c_zero]
        · have hbf : Nat.beq (Z1 (a 0 + 1) (a 4 - a 0)) 0 = false := Bool.eq_false_iff.mpr (fun h => hz (Nat.eq_of_beq_eq_true h))
          rw [show (2^2:ℕ) = 4 by decide, hbf, if_neg Bool.false_ne_true]
          simp only [VN, S6_eta, FP6, IH6]
          simp only [Zg, ZN, Zh, ZP, Qv]
          rw [show (2+2:ℕ) = 4 by decide] at hsp
          rw [show (64:ℕ) = 32*2 by decide, hsp.1, hsp.2,
              FH6 _ (fun i hi => ha (2+i) (by omega)) (by decide), Nat.add_zero,
              show 8*(a 2+1 - (a 0+1)) = 8*(a 2 - a 0) by omega, hlen, hss.1, hss.2]
          refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · rw [hL.1, hR.1, show (4:ℕ) = 2+2 by decide, Words.split (2^4096) 2 2,
                Nat.shiftLeft_eq, show (8192:ℕ) = 4096*2 by decide, pow_mul, Nat.mul_comm _ ((2^4096)^2)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only; rw [Nat.add_assoc]
          · rw [hL.2.1 (by decide), hR.2.1 (by decide), show 2-1 = 1 by decide, show (2^1:ℕ) = 1+1 by decide,
                Words.split (2^4096) 1 1, Nat.shiftLeft_eq, pow_one, Nat.mul_comm _ (2^4096)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only; rw [show 2*(1+j) = 2+2*j by ring, show 2+2*j+2 = 2+(2*j+2) by ring]
          · rw [hL.2.2.1 (by decide), hR.2.2.1 (by decide), show 2-1 = 1 by decide, show (2^1:ℕ) = 1+1 by decide,
                Words.split (2^4096) 1 1, Nat.shiftLeft_eq, pow_one, Nat.mul_comm _ (2^4096)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only; rw [show 2*(1+j) = 2+2*j by ring, show 2+2*j+2 = 2+(2*j+2) by ring]
          · simp [word, hlen]
          · simp [word, hlen]
          · simp [word, hlen]
      | succ k =>
        intro a ha hmon
        set n := 2^(k+2)
        have hn_pos : 0 < n := Nat.two_pow_pos (k+2)
        have hdim : 2^(k+3) = n + n := by dsimp [n]; rw [pow_succ']; ring
        have h0n := hmon 0 n (Nat.zero_le _) (by rw [hdim]; omega)
        have hn2 := hmon n (n+n) (by omega) (le_of_eq hdim.symm)
        have hlen : a (n+n) - a 0 = (a n - a 0) + (a (n+n) - a n) := by omega
        have hss := za6 (a 0 + 1) (a n - a 0) (a (n+n) - a n)
        rw [show a 0 + 1 + (a n - a 0) = a n + 1 by omega] at hss
        have hsp := Fp6 (nL:=n) (nR:=n) a (by rwa [← hdim])
        have hL := ih a (fun i hi => ha i (by rw [hdim]; omega)) (fun i j h1 h2 => hmon i j h1 (by rw [hdim]; omega))
        have hR := ih (fun i => a (n+i)) (fun i hi => ha (n+i) (by rw [hdim]; omega)) (fun i j h1 h2 => hmon (n+i) (n+j) (by omega) (by rw [hdim]; omega))
        dsimp only at hL hR; simp only [Nat.add_zero] at hR
        dsimp only; unfold JU6
        set n2 := 2^(k+1)
        have hd2 : 2^(k+3-1) = n2 + n2 := by dsimp [n2]; rw [pow_succ']; ring
        have hn2eq : n = 2*n2 := by dsimp [n, n2]; rw [pow_succ']
        set n4 := 2^k
        have hd4 : 2^(k+3-2) = n4 + n4 := by dsimp [n4]; rw [show k+3-2 = k+1 by omega, pow_succ']; ring
        have hn4eq : n = 4*n4 := by dsimp [n, n4]; rw [pow_succ', pow_succ']; ring
        have hstep1 (W : ℕ → ℕ → ℕ) (hA : ∀ fL fR, fL = word (2^4096) n (fun i => W (a i+1) (Z1 (a i+1) (a (i+1)-a i))) →
            fR = word (2^4096) n (fun i => W (a (n+i)+1) (Z1 (a (n+i)+1) (a (n+(i+1))-a (n+i)))) →
            fL + (fR <<< (4096*n)) = word (2^4096) (2^(k+3)) (fun i => W (a i+1) (Z1 (a i+1) (a (i+1)-a i)))) : True := trivial
        by_cases hz : Z1 (a 0 + 1) (a (2^(k+3)) - a 0) = 0
        · have hbt : Nat.beq (Z1 (a 0 + 1) (a (2^(k+3)) - a 0)) 0 = true := by rw [hz]; rfl
          rw [hbt, if_pos rfl]
          rw [hdim, hlen] at hz
          have hzL : Z1 (a 0 + 1) (a n - a 0) = 0 := by rw [← hss.1, hz, Nat.zero_mod]
          have hzR : Z1 (a n + 1) (a (n+n) - a n) = 0 := by rw [← hss.2, hz, Nat.zero_shiftRight]
          have hp0 (s0 e0:ℕ) : JU6 (k+2) s0 e0 0 = S6.zero := by cases k <;> rfl
          rw [hzL, hp0] at hL; rw [hzR, hp0] at hR
          have hcomb (s m : ℕ) (W : ℕ → ℕ → ℕ) (hsm : n = s * m) (hmd : 2^(k+3 - (if s=1 then 0 else if s=2 then 1 else 2)) = m + m)
              (hl0 : (0:ℕ) = word (2^4096) m (fun i => W (a (s*i)+1) (Z1 (a (s*i)+1) (a (s*i+s) - a (s*i)))))
              (hr0 : (0:ℕ) = word (2^4096) m (fun i => W (a (n+s*i)+1) (Z1 (a (n+s*i)+1) (a (n+(s*i+s)) - a (n+s*i))))) :
              (0:ℕ) = word (2^4096) (m+m) (fun i => W (a (s*i)+1) (Z1 (a (s*i)+1) (a (s*i+s) - a (s*i)))) := by
            rw [Words.split (2^4096) m m, ← hl0]
            have hr : word (2^4096) m (fun j => W (a (s*(m+j))+1) (Z1 (a (s*(m+j))+1) (a (s*(m+j)+s) - a (s*(m+j))))) = 0 :=
              (sum_congr rfl fun j _ => by dsimp only; rw [show s*(m+j) = n+s*j by rw [Nat.mul_add, ← hsm], show n+s*j+s = n+(s*j+s) by omega]).trans hr0.symm
            rw [hr, Nat.mul_zero, Nat.add_zero]
          refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · have h1L : (0:ℕ) = word (2^4096) n (fun i => W1 (a (1*i)+1) (Z1 (a (1*i)+1) (a (1*i+1) - a (1*i)))) :=
              hL.1.trans (sum_congr rfl fun i _ => by dsimp only; rw [Nat.one_mul])
            have h1R : (0:ℕ) = word (2^4096) n (fun i => W1 (a (n+1*i)+1) (Z1 (a (n+1*i)+1) (a (n+(1*i+1)) - a (n+1*i)))) :=
              hR.1.trans (sum_congr rfl fun i _ => by dsimp only; rw [Nat.one_mul])
            have hc1 := hcomb 1 n W1 (by omega) (by simpa only [↓reduceIte, Nat.sub_zero] using hdim) h1L h1R
            rw [hdim]; exact hc1.trans (sum_congr rfl fun i _ => by dsimp only; rw [Nat.one_mul])
          · rw [hd2]; exact hcomb 2 n2 W2a hn2eq (by simpa only [OfNat.ofNat_ne_one, ↓reduceIte] using hd2) (hL.2.1 (by omega)) (hR.2.1 (by omega))
          · rw [hd2]; exact hcomb 2 n2 W2b hn2eq (by simpa only [OfNat.ofNat_ne_one, ↓reduceIte] using hd2) (hL.2.2.1 (by omega)) (hR.2.2.1 (by omega))
          · rw [hd4]; exact hcomb 4 n4 W4a hn4eq (by simpa only [OfNat.ofNat_ne_one, (by decide : (4:ℕ) ≠ 2), ↓reduceIte] using hd4) (hL.2.2.2.1 (by omega)) (hR.2.2.2.1 (by omega))
          · rw [hd4]; exact hcomb 4 n4 W4b hn4eq (by simpa only [OfNat.ofNat_ne_one, (by decide : (4:ℕ) ≠ 2), ↓reduceIte] using hd4) (hL.2.2.2.2.1 (by omega)) (hR.2.2.2.2.1 (by omega))
          · rw [hd4]; exact hcomb 4 n4 W4c hn4eq (by simpa only [OfNat.ofNat_ne_one, (by decide : (4:ℕ) ≠ 2), ↓reduceIte] using hd4) (hL.2.2.2.2.2 (by omega)) (hR.2.2.2.2.2 (by omega))
        · have hbf : Nat.beq (Z1 (a 0 + 1) (a (2^(k+3)) - a 0)) 0 = false := Bool.eq_false_iff.mpr (fun h => hz (Nat.eq_of_beq_eq_true h))
          rw [hbf, if_neg Bool.false_ne_true]
          simp only [VN, S6_eta, FP6, IH6]
          simp only [Zg, ZN, Zh, ZP, Qv, Nat.one_shiftLeft]
          have hn_def : 2^(k+2) = n := rfl
          rw [hdim, hn_def, hsp.1, hsp.2, FH6 _ (fun i hi => ha (n+i) (by rw [hdim]; omega)) hn_pos]
          simp only [Nat.add_zero]
          rw [show 8*(a n+1 - (a 0+1)) = 8*(a n - a 0) by omega, hlen, hss.1, hss.2]
          have hjoin (s m sh : ℕ) (W : ℕ → ℕ → ℕ) (hsm : n = s * m) (hsh : sh = 4096 * m)
              {vL vR : ℕ}
              (hl : vL = word (2^4096) m (fun i => W (a (s*i)+1) (Z1 (a (s*i)+1) (a (s*i+s) - a (s*i)))))
              (hr : vR = word (2^4096) m (fun i => W (a (n+s*i)+1) (Z1 (a (n+s*i)+1) (a (n+(s*i+s)) - a (n+s*i))))) :
              vL + (vR <<< sh) = word (2^4096) (m+m) (fun i => W (a (s*i)+1) (Z1 (a (s*i)+1) (a (s*i+s) - a (s*i)))) := by
            rw [hl, hr, hsh, Words.split (2^4096) m m, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2^4096)^m)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only
            rw [show s*(m+j) = n+s*j by rw [Nat.mul_add, ← hsm], show n+s*j+s = n+(s*j+s) by omega]
          refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · have h1L : (JU6 (k+2) (a 0 + 1) (word (2^32) n a) (Z1 (a 0 + 1) (a n - a 0))).w1 =
                word (2^4096) n (fun i => W1 (a (1*i)+1) (Z1 (a (1*i)+1) (a (1*i+1) - a (1*i)))) :=
              hL.1.trans (sum_congr rfl fun i _ => by dsimp only; rw [Nat.one_mul])
            have h1R : (JU6 (k+2) (a n + 1) (word (2^32) n (fun j => a (n+j))) (Z1 (a n + 1) (a (n+n) - a n))).w1 =
                word (2^4096) n (fun i => W1 (a (n+1*i)+1) (Z1 (a (n+1*i)+1) (a (n+(1*i+1)) - a (n+1*i)))) :=
              hR.1.trans (sum_congr rfl fun i _ => by dsimp only; rw [Nat.one_mul])
            exact (hjoin 1 n (4096*n) W1 (by omega) rfl h1L h1R).trans (sum_congr rfl fun i _ => by dsimp only; rw [Nat.one_mul])
          · rw [hd2]; exact hjoin 2 n2 (2048*n) W2a hn2eq (by omega) (hL.2.1 (by omega)) (hR.2.1 (by omega))
          · rw [hd2]; exact hjoin 2 n2 (2048*n) W2b hn2eq (by omega) (hL.2.2.1 (by omega)) (hR.2.2.1 (by omega))
          · rw [hd4]; exact hjoin 4 n4 (1024*n) W4a hn4eq (by omega) (hL.2.2.2.1 (by omega)) (hR.2.2.2.1 (by omega))
          · rw [hd4]; exact hjoin 4 n4 (1024*n) W4b hn4eq (by omega) (hL.2.2.2.2.1 (by omega)) (hR.2.2.2.2.1 (by omega))
          · rw [hd4]; exact hjoin 4 n4 (1024*n) W4c hn4eq (by omega) (hL.2.2.2.2.2 (by omega)) (hR.2.2.2.2.2 (by omega))

noncomputable def zi1_6 (pA pB pC : S6) : S6 :=
  S6.casesOn pA fun w1A w2aA w2bA w4aA w4bA w4cA =>
  S6.casesOn pB fun w1B w2aB w2bB w4aB w4bB w4cB =>
  S6.casesOn pC fun w1C w2aC w2bC w4aC w4bC w4cC =>
  ⟨Nat.add w1A (Nat.shiftLeft (Nat.add w1B (Nat.shiftLeft w1C 131072)) 131072),
   Nat.add w2aA (Nat.shiftLeft (Nat.add w2aB (Nat.shiftLeft w2aC 65536)) 65536),
   Nat.add w2bA (Nat.shiftLeft (Nat.add w2bB (Nat.shiftLeft w2bC 65536)) 65536),
   Nat.add w4aA (Nat.shiftLeft (Nat.add w4aB (Nat.shiftLeft w4aC 32768)) 32768),
   Nat.add w4bA (Nat.shiftLeft (Nat.add w4bB (Nat.shiftLeft w4bC 32768)) 32768),
   Nat.add w4cA (Nat.shiftLeft (Nat.add w4cB (Nat.shiftLeft w4cC 32768)) 32768)⟩

theorem zqJ6 (pA pB pC : S6) :
    let res := zi1_6 pA pB pC
    res.w1 = pA.w1 + ((pB.w1 + (pC.w1 <<< 131072)) <<< 131072) ∧
    res.w2a = pA.w2a + ((pB.w2a + (pC.w2a <<< 65536)) <<< 65536) ∧
    res.w2b = pA.w2b + ((pB.w2b + (pC.w2b <<< 65536)) <<< 65536) ∧
    res.w4a = pA.w4a + ((pB.w4a + (pC.w4a <<< 32768)) <<< 32768) ∧
    res.w4b = pA.w4b + ((pB.w4b + (pC.w4b <<< 32768)) <<< 32768) ∧
    res.w4c = pA.w4c + ((pB.w4c + (pC.w4c <<< 32768)) <<< 32768) := by
  rcases pA with ⟨a1,a2,a3,a4,a5,a6⟩; rcases pB with ⟨b1,b2,b3,b4,b5,b6⟩; rcases pC with ⟨c1,c2,c3,c4,c5,c6⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def zfJ6 (blk:ℕ) : S6 :=
  if Nat.ble 7709 blk then S6.zero else
  Qn (Nat.shiftRight zcP.val (Nat.mul 3072 blk)) fun eSh =>
  Qn (Nat.land eSh zfA.val) fun e96 =>
  Qn (Nat.land e96 4294967295) fun e0 =>
  Qn (Nat.land (Nat.shiftRight eSh 3072) 4294967295) fun eEnd =>
  Qn (Nat.add e0 1) fun s0 =>
  Qn (WheelSheets.segment s0 (Nat.sub eEnd e0)) fun z =>
  if Nat.beq z 0 then S6.zero else
  Qn (Nat.land e96 zdO.val) fun eA =>
  Qn (Nat.shiftRight e96 1024) fun eBC =>
  Qn (Nat.land eBC zdO.val) fun eB =>
  Qn (Nat.shiftRight eBC 1024) fun eC =>
  Qn (Nat.add (Nat.land eB 4294967295) 1) fun sB =>
  Qn (Nat.add (Nat.land eC 4294967295) 1) fun sC =>
  Qn (Nat.mul 8 (Nat.sub sB s0)) fun bitsA =>
  Qn (Nat.mul 8 (Nat.sub sC sB)) fun bitsB =>
  Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bitsA) 1)) fun zA =>
  Qn (Nat.shiftRight z bitsA) fun zBC =>
  Qn (Nat.land zBC (Nat.sub (Nat.shiftLeft 1 bitsB) 1)) fun zB =>
  Qn (Nat.shiftRight zBC bitsB) fun zC =>
  zi1_6 (JU6 5 s0 eA zA) (JU6 5 sB eB zB) (JU6 5 sC eC zC)

noncomputable def rowCell (s : ℕ) (W : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < zw / s then W (eRaw (origin + s * i) + 1) (Z1 (eRaw (origin + s * i) + 1) (eRaw (origin + s * i + s) - eRaw (origin + s * i))) else 0

theorem rowCell_lt {s : ℕ} {W : ℕ → ℕ → ℕ} (hW : ∀ s0 z, W s0 z < 2^4096) (i : ℕ) :
    rowCell s W i < 2^4096 := by unfold rowCell; split_ifs; exact hW _ _; exact Nat.two_pow_pos _

theorem zrq6 (blk : ℕ) :
    let res := zfJ6 blk
    res.w1 = word (2^4096) 96 (fun i => rowCell 1 W1 (96*blk+i)) ∧
    res.w2a = word (2^4096) 48 (fun i => rowCell 2 W2a (48*blk+i)) ∧
    res.w2b = word (2^4096) 48 (fun i => rowCell 2 W2b (48*blk+i)) ∧
    res.w4a = word (2^4096) 24 (fun i => rowCell 4 W4a (24*blk+i)) ∧
    res.w4b = word (2^4096) 24 (fun i => rowCell 4 W4b (24*blk+i)) ∧
    res.w4c = word (2^4096) 24 (fun i => rowCell 4 W4c (24*blk+i)) := by
  intro res; dsimp only [res]
  by_cases hge : 7709 ≤ blk
  · have hzero : zfJ6 blk = S6.zero := by unfold zfJ6; rw [if_pos (Nat.ble_eq.mpr hge)]
    rw [hzero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (symm; apply sum_eq_zero; intro i _; dsimp only [rowCell, zw]; rw [if_neg (by omega), Nat.zero_mul])
  · have hbf : Nat.ble 7709 blk = false := Bool.eq_false_iff.mpr (fun h => hge (Nat.le_of_ble_eq_true h))
    let a : ℕ → ℕ := fun r => eRaw (origin + 96 * blk + r)
    have hE := zl0
    have hsh : zcP.val >>> (3072*blk) = word (2^32) (740065 - 96*blk) a := by
      rw [hE, show 3072*blk = 32*(96*blk) by ring]
      have hdim : 740065 = 96*blk + (740065 - 96*blk) := by omega
      have hsp := (Fp6 (nL:=96*blk) (nR:=740065 - 96*blk) (fun r => eRaw (origin+r)) (fun r _ => zaF _)).2
      rw [← hdim] at hsp; rw [hsp]; apply sum_congr rfl; intro r _; dsimp only [a]; rw [Nat.add_assoc]
    have hfit_a : ∀ r < 97, a r < 2^32 := fun r _ => zaF _
    have he96 : (word (2^32) (740065 - 96*blk) a) % 2^3072 = word (2^32) 96 a := by
      rw [show (3072:ℕ) = 32*96 by decide]
      have hdim : 740065 - 96*blk = 96 + (740065 - 96*blk - 96) := by omega
      have hsp := (Fp6 (nL:=96) (nR:=740065 - 96*blk - 96) a (fun r _ => zaF _)).1
      rwa [← hdim] at hsp
    have he0 : word (2^32) 96 a % 2^32 = a 0 := FH6 a (fun r hr => hfit_a r (by omega)) (by decide)
    have heEnd : (word (2^32) (740065 - 96*blk) a >>> 3072) % 2^32 = a 96 := by
      rw [show (3072:ℕ) = 32*96 by decide]
      have hdim : 740065 - 96*blk = 96 + (740065 - 96*blk - 96) := by omega
      have hsp := (Fp6 (nL:=96) (nR:=740065 - 96*blk - 96) a (fun r _ => zaF _)).2
      rw [← hdim] at hsp; rw [hsp, FH6 _ (fun r _ => zaF _) (by omega), Nat.add_zero]
    have hmon : ∀ i j, i ≤ j → j ≤ 96 → a i ≤ a j := fun i j hij hj => by
      dsimp only [a, eRaw]
      exact min_le_min le_rfl (Nat.sub_le_sub_right (IV (by omega) (by dsimp only [origin]; omega)) 1)
    have ze0 := Fp6 (nL:=32) (nR:=64) a (fun r hr => hfit_a r (by omega))
    have zdw := Fp6 (nL:=32) (nR:=32) (fun r => a (32+r)) (fun r hr => hfit_a (32+r) (by omega))
    have ha032 := hmon 0 32 (by decide) (by decide)
    have ha3264 := hmon 32 64 (by decide) (by decide)
    have ha6496 := hmon 64 96 (by decide) (by decide)
    have hlen1 : a 96 - a 0 = (a 32 - a 0) + (a 96 - a 32) := by omega
    have hlen2 : a 96 - a 32 = (a 64 - a 32) + (a 96 - a 64) := by omega
    have hss1 := za6 (a 0 + 1) (a 32 - a 0) (a 96 - a 32)
    rw [show a 0 + 1 + (a 32 - a 0) = a 32 + 1 by omega] at hss1
    have hss2 := za6 (a 32 + 1) (a 64 - a 32) (a 96 - a 64)
    rw [show a 32 + 1 + (a 64 - a 32) = a 64 + 1 by omega] at hss2
    have hA := zfI6 5 a (fun r hr => hfit_a r (by omega)) (fun i j h1 h2 => hmon i j h1 (by omega))
    have hB := zfI6 5 (fun r => a (32+r)) (fun r hr => hfit_a (32+r) (by omega)) (fun i j h1 h2 => hmon (32+i) (32+j) (by omega) (by omega))
    have hC := zfI6 5 (fun r => a (64+r)) (fun r hr => hfit_a (64+r) (by omega)) (fun i j h1 h2 => hmon (64+i) (64+j) (by omega) (by omega))
    rw [show (2^5:ℕ) = 32 by decide, show 5 - 1 = 4 by decide, show 5 - 2 = 3 by decide,
        show (2^4:ℕ) = 16 by decide, show (2^3:ℕ) = 8 by decide] at hA hB hC
    rw [Nat.add_zero, show 32+32 = 64 by decide] at hB
    rw [Nat.add_zero, show 64+32 = 96 by decide] at hC
    have hsp3 (s m : ℕ) (W : ℕ → ℕ → ℕ) (hsm : s * m = 32) (hspos : 0 < s) (hdiv : s ∣ 96) :
        word (2^4096) (3*m) (fun i => rowCell s W ((3*m)*blk + i)) =
          word (2^4096) m (fun i => W (a (s*i)+1) (Z1 (a (s*i)+1) (a (s*i+s) - a (s*i)))) +
          (2^4096)^m * (word (2^4096) m (fun i => W (a (32+s*i)+1) (Z1 (a (32+s*i)+1) (a (32+(s*i+s)) - a (32+s*i)))) +
          (2^4096)^m * word (2^4096) m (fun i => W (a (64+s*i)+1) (Z1 (a (64+s*i)+1) (a (64+(s*i+s)) - a (64+s*i))))) := by
      have h3m : 3*m = m + (m + m) := by omega
      have hblk3 : s * ((3*m)*blk) = 96 * blk := by
        calc s * ((3*m)*blk) = (3*(s*m))*blk := by ring
          _ = 96*blk := by rw [hsm]
      have hzw_div : s * (zw / s) = zw := Nat.mul_div_cancel' (dvd_trans hdiv (by decide : 96 ∣ zw))
      have hlt_cell : ∀ t < 3*m, (3*m)*blk + t < zw / s := fun t ht => by
        have hlt_s : s * ((3*m)*blk + t) < s * (zw / s) := by
          rw [Nat.mul_add, hblk3, hzw_div]
          have : s * t < 96 := by
            calc s * t < s * (3*m) := Nat.mul_lt_mul_of_pos_left ht hspos
              _ = 3 * (s * m) := by ring
              _ = 96 := by rw [hsm]
          dsimp only [zw]; omega
        exact Nat.lt_of_mul_lt_mul_left hlt_s
      have hsp_w := Words.split (2^4096) m (m+m) (fun i => rowCell s W ((3*m)*blk + i))
      rw [← h3m] at hsp_w
      rw [hsp_w, Words.split (2^4096) m m]
      refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^m * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^m * ·) ?_)))
      · apply sum_congr rfl; intro i hi; have hlt := mem_range.mp hi; dsimp only [rowCell, a]
        have h1 : origin + s*((3*m)*blk + i) = origin + 96*blk + s*i := by rw [Nat.mul_add, hblk3]; ring
        have h2 : origin + 96*blk + s*i + s = origin + 96*blk + (s*i+s) := by ring
        rw [if_pos (hlt_cell i (by omega)), h1, h2]
      · apply sum_congr rfl; intro i hi; have hlt := mem_range.mp hi; dsimp only [rowCell, a]
        have h1 : origin + s*((3*m)*blk + (m+i)) = origin + 96*blk + (32+s*i) := by rw [Nat.mul_add, Nat.mul_add, hblk3, hsm]; ring
        have h2 : origin + 96*blk + (32+s*i) + s = origin + 96*blk + (32+(s*i+s)) := by ring
        rw [if_pos (hlt_cell (m+i) (by omega)), h1, h2]
      · apply sum_congr rfl; intro i hi; have hlt := mem_range.mp hi; dsimp only [rowCell, a]
        have h1 : origin + s*((3*m)*blk + (m+(m+i))) = origin + 96*blk + (64+s*i) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, hblk3, hsm]; ring
        have h2 : origin + 96*blk + (64+s*i) + s = origin + 96*blk + (64+(s*i+s)) := by ring
        rw [if_pos (hlt_cell (m+(m+i)) (by omega)), h1, h2]
    by_cases hz : Z1 (a 0 + 1) (a 96 - a 0) = 0
    · have hbt : Nat.beq (Z1 (a 0 + 1) (a 96 - a 0)) 0 = true := by rw [hz]; rfl
      have hres_z : zfJ6 blk = S6.zero := by
        unfold zfJ6; rw [hbf, if_neg Bool.false_ne_true, Qv, Zh, hsh, VN, zqK6, he96, VN, FP6, he0, VN, FP6, Qv, heEnd, VN, Zg, VN, ZN, WheelSheets.segment_eq, VN, hbt, if_pos rfl]
      rw [hres_z]
      have hzA : Z1 (a 0 + 1) (a 32 - a 0) = 0 := by rw [← hss1.1, ← hlen1, hz, Nat.zero_mod]
      have hzBC : Z1 (a 32 + 1) (a 96 - a 32) = 0 := by rw [← hss1.2, ← hlen1, hz, Nat.zero_shiftRight]
      have hzB : Z1 (a 32 + 1) (a 64 - a 32) = 0 := by rw [← hss2.1, ← hlen2, hzBC, Nat.zero_mod]
      have hzC : Z1 (a 64 + 1) (a 96 - a 64) = 0 := by rw [← hss2.2, ← hlen2, hzBC, Nat.zero_shiftRight]
      rw [hzA, show JU6 5 (a 0 + 1) (word (2^32) 32 a) 0 = S6.zero from rfl] at hA
      rw [hzB, show JU6 5 (a 32 + 1) (word (2^32) 32 (fun r => a (32+r))) 0 = S6.zero from rfl] at hB
      rw [hzC, show JU6 5 (a 64 + 1) (word (2^32) 32 (fun r => a (64+r))) 0 = S6.zero from rfl] at hC
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hsp3 1 32 W1 (by decide) (by decide) (by decide); simp only [Nat.one_mul, show 3*32 = 96 by decide] at h; rw [h, ← hA.1, ← hB.1, ← hC.1]; simp only [S6.zero, Nat.mul_zero, Nat.add_zero]
      · have h := hsp3 2 16 W2a (by decide) (by decide) (by decide); rw [show 3*16 = 48 by decide] at h; rw [h, ← hA.2.1 (by decide), ← hB.2.1 (by decide), ← hC.2.1 (by decide)]; simp only [S6.zero, Nat.mul_zero, Nat.add_zero]
      · have h := hsp3 2 16 W2b (by decide) (by decide) (by decide); rw [show 3*16 = 48 by decide] at h; rw [h, ← hA.2.2.1 (by decide), ← hB.2.2.1 (by decide), ← hC.2.2.1 (by decide)]; simp only [S6.zero, Nat.mul_zero, Nat.add_zero]
      · have h := hsp3 4 8 W4a (by decide) (by decide) (by decide); rw [show 3*8 = 24 by decide] at h; rw [h, ← hA.2.2.2.1 (by decide), ← hB.2.2.2.1 (by decide), ← hC.2.2.2.1 (by decide)]; simp only [S6.zero, Nat.mul_zero, Nat.add_zero]
      · have h := hsp3 4 8 W4b (by decide) (by decide) (by decide); rw [show 3*8 = 24 by decide] at h; rw [h, ← hA.2.2.2.2.1 (by decide), ← hB.2.2.2.2.1 (by decide), ← hC.2.2.2.2.1 (by decide)]; simp only [S6.zero, Nat.mul_zero, Nat.add_zero]
      · have h := hsp3 4 8 W4c (by decide) (by decide) (by decide); rw [show 3*8 = 24 by decide] at h; rw [h, ← hA.2.2.2.2.2 (by decide), ← hB.2.2.2.2.2 (by decide), ← hC.2.2.2.2.2 (by decide)]; simp only [S6.zero, Nat.mul_zero, Nat.add_zero]
    · have hbf2 : Nat.beq (Z1 (a 0 + 1) (a 96 - a 0)) 0 = false := Bool.eq_false_iff.mpr (fun h => hz (Nat.eq_of_beq_eq_true h))
      rw [show (32+64:ℕ) = 96 by decide, show 32*32 = 1024 by decide] at ze0
      rw [show (32+32:ℕ) = 64 by decide, show 32*32 = 1024 by decide] at zdw
      have zo6 : (fun j => a (32+(32+j))) = (fun r => a (64+r)) := funext fun j => by rw [← Nat.add_assoc]
      rw [zo6] at zdw
      have hres_nz : zfJ6 blk = zi1_6
          (JU6 5 (a 0 + 1) (word (2^32) 32 a) (Z1 (a 0 + 1) (a 32 - a 0)))
          (JU6 5 (a 32 + 1) (word (2^32) 32 (fun r => a (32+r))) (Z1 (a 32 + 1) (a 64 - a 32)))
          (JU6 5 (a 64 + 1) (word (2^32) 32 (fun r => a (64+r))) (Z1 (a 64 + 1) (a 96 - a 64))) := by
        unfold zfJ6
        rw [hbf, if_neg Bool.false_ne_true, Qv, Zh, hsh, VN, zqK6, he96, VN, FP6, he0, VN, FP6, Qv, heEnd, VN, Zg, VN, ZN, WheelSheets.segment_eq, VN,
            hbf2, if_neg Bool.false_ne_true,
            zi2_6, ze0.1, VN, Qv, ze0.2, VN, zi2_6, zdw.1, VN, Qv, zdw.2, VN,
            FP6, Zg, FH6 _ (fun r hr => hfit_a (32+r) (by omega)) (by decide), Nat.add_zero, VN,
            FP6, Zg, FH6 _ (fun r hr => hfit_a (64+r) (by omega)) (by decide), Nat.add_zero, VN,
            Zh, ZN, show 8*(a 32+1 - (a 0+1)) = 8*(a 32 - a 0) by omega, VN,
            Zh, ZN, show 8*(a 64+1 - (a 32+1)) = 8*(a 64 - a 32) by omega, VN,
            IH6, hlen1, hss1.1, VN, Qv, hss1.2, VN, IH6, hlen2, hss2.1, VN, Qv, hss2.2, VN]
      rw [hres_nz]
      have hjp := zqJ6
        (JU6 5 (a 0 + 1) (word (2^32) 32 a) (Z1 (a 0 + 1) (a 32 - a 0)))
        (JU6 5 (a 32 + 1) (word (2^32) 32 (fun r => a (32+r))) (Z1 (a 32 + 1) (a 64 - a 32)))
        (JU6 5 (a 64 + 1) (word (2^32) 32 (fun r => a (64+r))) (Z1 (a 64 + 1) (a 96 - a 64)))
      have hsh_gen (m x : ℕ) : x <<< (4096*m) = (2^4096)^m * x := by rw [Nat.shiftLeft_eq, ← pow_mul, Nat.mul_comm]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hsp3 1 32 W1 (by decide) (by decide) (by decide); simp only [Nat.one_mul, show 3*32 = 96 by decide] at h
        rw [hjp.1, h, show (131072:ℕ) = 4096*32 by decide, hsh_gen, hsh_gen, hA.1, hB.1, hC.1]
      · have h := hsp3 2 16 W2a (by decide) (by decide) (by decide); rw [show 3*16 = 48 by decide] at h
        rw [hjp.2.1, h, show (65536:ℕ) = 4096*16 by decide, hsh_gen, hsh_gen, hA.2.1 (by decide), hB.2.1 (by decide), hC.2.1 (by decide)]
      · have h := hsp3 2 16 W2b (by decide) (by decide) (by decide); rw [show 3*16 = 48 by decide] at h
        rw [hjp.2.2.1, h, show (65536:ℕ) = 4096*16 by decide, hsh_gen, hsh_gen, hA.2.2.1 (by decide), hB.2.2.1 (by decide), hC.2.2.1 (by decide)]
      · have h := hsp3 4 8 W4a (by decide) (by decide) (by decide); rw [show 3*8 = 24 by decide] at h
        rw [hjp.2.2.2.1, h, show (32768:ℕ) = 4096*8 by decide, hsh_gen, hsh_gen, hA.2.2.2.1 (by decide), hB.2.2.2.1 (by decide), hC.2.2.2.1 (by decide)]
      · have h := hsp3 4 8 W4b (by decide) (by decide) (by decide); rw [show 3*8 = 24 by decide] at h
        rw [hjp.2.2.2.2.1, h, show (32768:ℕ) = 4096*8 by decide, hsh_gen, hsh_gen, hA.2.2.2.2.1 (by decide), hB.2.2.2.2.1 (by decide), hC.2.2.2.2.1 (by decide)]
      · have h := hsp3 4 8 W4c (by decide) (by decide) (by decide); rw [show 3*8 = 24 by decide] at h
        rw [hjp.2.2.2.2.2, h, show (32768:ℕ) = 4096*8 by decide, hsh_gen, hsh_gen, hA.2.2.2.2.2 (by decide), hB.2.2.2.2.2 (by decide), hC.2.2.2.2.2 (by decide)]

noncomputable def PC6 : ℕ → ℕ → S6
  | 0, blk => zfJ6 blk
  | d+1, blk =>
    Qn (Nat.shiftLeft 1 d) fun n =>
    S6.casesOn (PC6 d blk) fun w1L w2aL w2bL w4aL w4bL w4cL =>
    S6.casesOn (PC6 d (Nat.add blk n)) fun w1R w2aR w2bR w4aR w4bR w4cR =>
    ⟨Nat.add w1L (Nat.shiftLeft w1R (Nat.mul 393216 n)),
     Nat.add w2aL (Nat.shiftLeft w2aR (Nat.mul 196608 n)),
     Nat.add w2bL (Nat.shiftLeft w2bR (Nat.mul 196608 n)),
     Nat.add w4aL (Nat.shiftLeft w4aR (Nat.mul 98304 n)),
     Nat.add w4bL (Nat.shiftLeft w4bR (Nat.mul 98304 n)),
     Nat.add w4cL (Nat.shiftLeft w4cR (Nat.mul 98304 n))⟩

theorem zrr6 : ∀ d blk,
    let res := PC6 d blk
    res.w1 = word (2^4096) (96*2^d) (fun i => rowCell 1 W1 (96*blk+i)) ∧
    res.w2a = word (2^4096) (48*2^d) (fun i => rowCell 2 W2a (48*blk+i)) ∧
    res.w2b = word (2^4096) (48*2^d) (fun i => rowCell 2 W2b (48*blk+i)) ∧
    res.w4a = word (2^4096) (24*2^d) (fun i => rowCell 4 W4a (24*blk+i)) ∧
    res.w4b = word (2^4096) (24*2^d) (fun i => rowCell 4 W4b (24*blk+i)) ∧
    res.w4c = word (2^4096) (24*2^d) (fun i => rowCell 4 W4c (24*blk+i)) := by
  intro d
  induction d with
  | zero => intro blk; simpa only [PC6, pow_zero, Nat.mul_one] using zrq6 blk
  | succ d ih =>
    intro blk; dsimp only; unfold PC6; simp only [VN, S6_eta, Zg, Zh, ZP, Nat.one_shiftLeft]
    set n := 2^d
    have hL := ih blk; have hR := ih (blk + n)
    have hstep (c sh : ℕ) (f : ℕ → ℕ) {vL vR : ℕ} (hsh : sh = 4096 * c)
        (hl : vL = word (2^4096) (c*n) (fun i => f (c*blk+i)))
        (hr : vR = word (2^4096) (c*n) (fun i => f (c*(blk+n)+i))) :
        vL + (vR <<< (sh * n)) = word (2^4096) (c*2^(d+1)) (fun i => f (c*blk+i)) := by
      rw [hl, hr, show c*2^(d+1) = c*n + c*n by dsimp [n]; rw [pow_succ']; ring,
          Words.split (2^4096) (c*n) (c*n), Nat.shiftLeft_eq,
          show sh*n = 4096*(c*n) by rw [hsh]; ring, pow_mul, Nat.mul_comm _ ((2^4096)^(c*n))]
      refine congrArg (fun z => _ + (2^4096)^(c*n) * z) ?_
      apply sum_congr rfl; intro i _; dsimp only; rw [show c*(blk+n)+i = c*blk+(c*n+i) by ring]
    refine ⟨hstep 96 393216 _ rfl hL.1 hR.1,
            hstep 48 196608 _ rfl hL.2.1 hR.2.1,
            hstep 48 196608 _ rfl hL.2.2.1 hR.2.2.1,
            hstep 24 98304 _ rfl hL.2.2.2.1 hR.2.2.2.1,
            hstep 24 98304 _ rfl hL.2.2.2.2.1 hR.2.2.2.2.1,
            hstep 24 98304 _ rfl hL.2.2.2.2.2 hR.2.2.2.2.2⟩

theorem zdV6 (a b:ℕ) : Nat.lor a b = a ||| b := rfl
theorem zdW6 (a b:ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem zgL6 : ∀ (a b:ℕ), (∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true)) →
    ∀ i, (a+b).testBit i = (a.testBit i || b.testBit i) := by
  intro a b hdisj
  induction n : a + b using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    subst n; intro i
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have ha0 := Nat.mod_two_eq_zero_or_one a; have hb0 := Nat.mod_two_eq_zero_or_one b
      have hnc : a % 2 + b % 2 < 2 := by
        rcases ha0 with ha | ha <;> rcases hb0 with hb | hb
        · omega
        · omega
        · omega
        · exfalso; apply hdisj 0; simp [Nat.testBit_zero, ha, hb]
      have YW : (a+b)/2 = a/2 + b/2 := by omega
      have Ye : (a+b) % 2 = a % 2 + b % 2 := by omega
      cases i with
      | zero => simp only [Nat.testBit_zero, Ye]; rcases ha0 with ha | ha <;> rcases hb0 with hb | hb <;> simp [ha, hb] at hnc ⊢
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, YW]
        exact ih (a/2+b/2) (by omega) (a/2) (b/2) (fun j h => hdisj (j+1) (by simpa only [Nat.testBit_succ] using h)) rfl k

theorem zf4_6 {x p:ℕ} (hb : x.testBit p = true) :
    2^p ≤ x ∧ ∀ i, (x - 2^p).testBit i = if i = p then false else x.testBit i := by
  have hge : 2^p ≤ x := by by_contra! hlt; have := Nat.testBit_lt_two_pow hlt; rw [hb] at this; cases this
  refine ⟨hge, ?_⟩
  have hsub_bit : (x - 2^p).testBit p = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have YW : (x - 2^p)/2^p = x/2^p - 1 := by
      have h1 := Nat.add_div_right (x - 2^p) (Nat.two_pow_pos p); rw [Nat.sub_add_cancel hge] at h1; exact Nat.eq_sub_of_add_eq h1.symm
    rw [YW]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hb
    have hodd : (x/2^p) % 2 = 1 := by rcases Nat.mod_two_eq_zero_or_one (x/2^p) with h | h; rw [h] at hb; cases hb; exact h
    have hdm := Nat.div_add_mod (x/2^p) 2
    rw [Nat.and_comm, Nat.and_one_is_mod, show (x/2^p - 1) % 2 = 0 by omega]; rfl
  have hdisj : ∀ i, ¬ ((x - 2^p).testBit i = true ∧ (2^p).testBit i = true) := by
    intro i ⟨h1, h2⟩; rw [Nat.testBit_two_pow] at h2; have hip := of_decide_eq_true h2; subst hip; rw [hsub_bit] at h1; cases h1
  have Po := zgL6 (x - 2^p) (2^p) hdisj; rw [Nat.sub_add_cancel hge] at Po
  intro i; specialize Po i; rw [Nat.testBit_two_pow] at Po
  by_cases hip : i = p
  · subst hip; rw [if_pos rfl, hsub_bit]
  · rw [decide_eq_false (Ne.symm hip), Bool.or_false] at Po; rw [if_neg hip, Po]

theorem zgl6 {x p:ℕ} (hb : x.testBit p = false) :
    ∀ i, (x + 2^p).testBit i = if i = p then true else x.testBit i := by
  have hdisj : ∀ i, ¬ (x.testBit i = true ∧ (2^p).testBit i = true) := by
    intro i ⟨h1, h2⟩; rw [Nat.testBit_two_pow] at h2; have hip := of_decide_eq_true h2; subst hip; rw [hb] at h1; cases h1
  have Po := zgL6 x (2^p) hdisj
  intro i; rw [Po i, Nat.testBit_two_pow]
  by_cases hip : i = p
  · subst hip; rw [if_pos rfl, decide_eq_true rfl, Bool.or_true]
  · rw [if_neg hip, decide_eq_false (Ne.symm hip), Bool.or_false]

theorem zgS6 : ∀ {n:ℕ}, n ≠ 0 → ∃ q, n.testBit q = true := by
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · obtain ⟨q, hq⟩ := ih (m/2) (by omega) (by omega); exact ⟨q+1, by rwa [Nat.testBit_succ]⟩
    · exact ⟨0, by simp [Nat.testBit_zero, ho]⟩

theorem zbd6 {i j idx:ℕ} (hij : i < j) :
    ∀ p, (JJ i j idx).testBit p = if p = i then idx.testBit j else if p = j then idx.testBit i else idx.testBit p := by
  have hne : i ≠ j := by omega
  have hle_pow : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij.le
  have VD : (2^j - 2^i) + 2^i = 2^j := Nat.sub_add_cancel hle_pow
  unfold JJ
  cases hb0 : idx.testBit i <;> cases hb1 : idx.testBit j
  · simp only [↓reduceIte]; intro p; split_ifs with h1 h2; subst h1; exact hb0; subst h2; exact hb1; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have Qm := zf4_6 hb1; have hsub_i : (idx - 2^j).testBit i = false := by rw [Qm.2 i, if_neg hne, hb0]
    have heq : idx - (2^j - 2^i) = (idx - 2^j) + 2^i := by
      have hge : 2^j ≤ idx := Qm.1
      have hle : 2^i ≤ 2^j := hle_pow
      generalize (2^i : ℕ) = a at hle ⊢
      generalize (2^j : ℕ) = b at hge hle ⊢
      omega
    rw [heq]; intro p; rw [zgl6 hsub_i p, Qm.2 p]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have Qm := zf4_6 hb0; have hsub_j : (idx - 2^i).testBit j = false := by rw [Qm.2 j, if_neg (Ne.symm hne), hb1]
    have heq : idx + (2^j - 2^i) = (idx - 2^i) + ((2^j - 2^i) + 2^i) := by
      have hge1 : 2^i ≤ idx := Qm.1
      generalize (2^i : ℕ) = a at hge1 ⊢
      generalize (2^j : ℕ) = b
      omega
    rw [heq, VD]; intro p; rw [zgl6 hsub_j p, Qm.2 p]
    by_cases h1 : p = i
    · subst h1; simp [hne]
    · by_cases h2 : p = j; subst h2; simp [Ne.symm hne]; simp [h1, h2]
  · simp only [↓reduceIte]; intro p; split_ifs with h1 h2; subst h1; exact hb0; subst h2; exact hb1; rfl

theorem zf7_6 {N i j idx:ℕ} (hij : i < j) (hjN : j < N) (zE : idx < 2^N) : JJ i j idx < 2^N := by
  by_contra! hge
  obtain ⟨q, hq⟩ := zgS6 (show JJ i j idx / 2^N ≠ 0 by have := Nat.div_pos hge (Nat.two_pow_pos N); omega)
  have htb : (JJ i j idx).testBit (N+q) = true := by
    rwa [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
  rw [zbd6 hij (N+q), if_neg (by omega), if_neg (by omega)] at htb
  rw [Nat.testBit_lt_two_pow (zE.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at htb; cases htb

theorem zle6 (d h t:ℕ) (hh : 0 < h) :
    (Yj d (2*h) h).testBit t = decide (t/h < 2^(d+1) ∧ (t/h) % 2 = 0) := by
  rw [Kz, QI (by omega) _ (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos h) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Nat.testBit_two_pow_sub_one]
  have hd : t/(2*h) = (t/h)/2 := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have Ye : t % (2*h) < h ↔ (t/h) % 2 = 0 := by
    have h1 := Nat.div_add_mod t h; have h2 := Nat.div_add_mod (t/h) 2
    have h3 : t = 2*h*((t/h)/2) + (h*((t/h) % 2) + t % h) := by nlinarith
    have hlt1 : t % h < h := Nat.mod_lt t hh
    have hlt2 : h*((t/h) % 2) + t % h < 2*h := by rcases Nat.mod_two_eq_zero_or_one (t/h) with hm | hm <;> (rw [hm]; omega)
    have hmt : t % (2*h) = h*((t/h) % 2) + t % h := by
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    rw [hmt]; rcases Nat.mod_two_eq_zero_or_one (t/h) with he | ho
    · rw [he, Nat.mul_zero, Nat.zero_add]; simp [hlt1]
    · rw [ho, Nat.mul_one]; simp [show ¬ h + t % h < h by omega]
  have hlt_iff : (t/h)/2 < 2^d ↔ t/h < 2^(d+1) := by rw [pow_succ', Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
  have hd1 : decide ((t/h)/2 < 2^d) = decide (t/h < 2^(d+1)) := decide_eq_decide.mpr hlt_iff
  have hd2 : decide (t % (2*h) < h) = decide ((t/h) % 2 = 0) := decide_eq_decide.mpr Ye
  rw [hd, hd1, hd2]
  by_cases h1 : t/h < 2^(d+1) <;> by_cases h2 : (t/h) % 2 = 0 <;> simp [h1, h2]

theorem zf8_6 (n j:ℕ) : n.testBit j = decide ((n/2^j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n/2^j) with h | h <;> simp [h]

theorem zrc6 {N i j:ℕ} (hij : i < j) (hjN : j < N) :
    let st := KG N i j
    st.1 = 8*(2^j - 2^i) ∧
    (∀ t, st.2.testBit t = decide (t/8 < 2^N ∧ (t/8).testBit j = false ∧ (t/8).testBit i = true)) := by
  dsimp only [KG]; simp only [ZN, Zh, ZP, Qy, Nat.one_shiftLeft]
  have h8i : 8 <<< i = 8*2^i := Nat.shiftLeft_eq _ _
  have h16i : 16 <<< i = 2*(8*2^i) := by rw [Nat.shiftLeft_eq]; ring
  have h8j : 8 <<< j = 8*2^j := Nat.shiftLeft_eq _ _
  have h16j : 16 <<< j = 2*(8*2^j) := by rw [Nat.shiftLeft_eq]; ring
  have hpos8i : 0 < 8*2^i := by positivity
  have hpos8j : 0 < 8*2^j := by positivity
  have hc_bit : ∀ t, ((Yj (N - 1 - i) (16 <<< i) (8 <<< i)) <<< (8 <<< i)).testBit t =
      decide (t/8 < 2^N ∧ (t/8).testBit i = true) := by
    intro t; rw [h8i, h16i, Nat.testBit_shiftLeft, zle6 _ _ _ hpos8i]
    have VD : 2^(N - 1 - i + 1) = 2^(N - i) := by congr 1; omega
    rw [VD]; have hdiv_eq : t/(8*2^i) = (t/8)/2^i := by rw [← Nat.div_div_eq_div_mul]
    by_cases hge : 8*2^i ≤ t
    · have hsub_div : (t - 8*2^i)/(8*2^i) = (t/8)/2^i - 1 := by
        have h1 := Nat.add_div_right (t - 8*2^i) hpos8i; rw [Nat.sub_add_cancel hge, hdiv_eq] at h1; exact Nat.eq_sub_of_add_eq h1.symm
      have hpos_q : 0 < (t/8)/2^i := by rw [← hdiv_eq]; exact Nat.div_pos hge hpos8i
      rw [decide_eq_true hge, Bool.true_and, hsub_div, zf8_6]
      refine decide_eq_decide.mpr ?_; rw [decide_eq_true_eq]
      have hltN : (t/8)/2^i < 2^(N - i) ↔ t/8 < 2^N := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i), ← pow_add, show N - i + i = N by omega]
      have heven : 2^(N - i) = 2*2^(N - i - 1) := by rw [← pow_succ', show N - i - 1 + 1 = N - i by omega]
      have hdm := Nat.div_add_mod ((t/8)/2^i) 2
      rcases Nat.mod_two_eq_zero_or_one ((t/8)/2^i) with h | h <;> omega
    · rw [decide_eq_false hge, Bool.false_and]
      have hq0 : (t/8)/2^i = 0 := by rw [← hdiv_eq]; exact Nat.div_eq_of_lt (by omega)
      rw [zf8_6, hq0]; simp
  have hr_bit : ∀ t, (Yj (N - 1 - j) (16 <<< j) (8 <<< j)).testBit t =
      decide (t/8 < 2^N ∧ (t/8).testBit j = false) := by
    intro t; rw [h8j, h16j, zle6 _ _ _ hpos8j, zf8_6]
    have VD : 2^(N - 1 - j + 1) = 2^(N - j) := by congr 1; omega
    have hdiv_eq : t/(8*2^j) = (t/8)/2^j := by rw [← Nat.div_div_eq_div_mul]
    rw [VD, hdiv_eq]
    have hltN : (t/8)/2^j < 2^(N - j) ↔ t/8 < 2^N := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show N - j + j = N by omega]
    have hmod0 : ((t/8)/2^j) % 2 = 0 ↔ decide (((t/8)/2^j) % 2 = 1) = false := by
      rcases Nat.mod_two_eq_zero_or_one ((t/8)/2^j) with h | h <;> simp [h]
    exact decide_eq_decide.mpr (and_congr hltN hmod0)
  refine ⟨trivial, fun t => ?_⟩
  rw [Nat.testBit_and, hr_bit, hc_bit]
  by_cases h1 : t/8 < 2^N <;> cases h2 : (t/8).testBit j <;> cases h3 : (t/8).testBit i <;> simp [h1]

theorem zs6_6 {N i j x:ℕ} (hij : i < j) (hjN : j < N) (hx : x < 2^(8*2^N)) :
    Fn (KG N i j) x < 2^(8*2^N) ∧
    ∀ t < 8*2^N, (Fn (KG N i j) x).testBit t = x.testBit (8*JJ i j (t/8) + t % 8) := by
  have hb := zrc6 hij hjN; rcases hst : KG N i j with ⟨δ, m01⟩; rw [hst] at hb; dsimp only at hb
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨Nat.two_pow_pos _, fun t _ => by simp [Fn, bindN_eq]⟩
  · have hbf : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (fun h => hx0 (Nat.eq_of_beq_eq_true h))
    have U9 : ∀ t, (Fn (δ, m01) x).testBit t = if t/8 < 2^N then x.testBit (8*JJ i j (t/8) + t % 8) else false := by
      intro t; set dIdx := 2^j - 2^i; have hδ' : δ = 8*dIdx := hb.1
      unfold Fn; dsimp only; rw [bindN_eq, hbf, if_neg Bool.false_ne_true, bindN_eq]
      rw [zdW6, zdV6, ZP, Qy, zdW6, Qv, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
          Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hδ', hb.2, hb.2]
      have hnot_shl : ∀ (hbad : (t/8).testBit j = false ∨ (t/8).testBit i = true),
          (decide (8*dIdx ≤ t) && ((x.testBit (t - 8*dIdx) ^^ x.testBit (8*dIdx+(t - 8*dIdx))) &&
            decide ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true))) = false := by
        intro hbad; by_cases hge : 8*dIdx ≤ t
        · rw [decide_eq_true hge, Bool.true_and]
          have hne : ¬ ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true) := by
            rintro ⟨_, hj', hi'⟩
            have he : JJ i j ((t - 8*dIdx)/8) = t/8 := by unfold JJ; rw [hi', hj']; simp only [Bool.true_eq_false, ↓reduceIte]; dsimp [dIdx]; omega
            rcases hbad with hj0 | hi1
            · have hs := zbd6 (idx:=(t - 8*dIdx)/8) hij j; rw [he, if_neg (by omega), if_pos rfl, hi', hj0] at hs; cases hs
            · have hs := zbd6 (idx:=(t - 8*dIdx)/8) hij i; rw [he, if_pos rfl, hj', hi1] at hs; cases hs
          rw [decide_eq_false hne, Bool.and_false]
        · rw [decide_eq_false hge, Bool.false_and]
      by_cases hlt : t/8 < 2^N
      · rw [if_pos hlt]
        cases hj' : (t/8).testBit j <;> cases hi' : (t/8).testBit i
        · have hsw : JJ i j (t/8) = t/8 := by unfold JJ; rw [hi', hj']; rfl
          rw [hnot_shl (Or.inl hj'), decide_eq_false (by simp [hj', hi']), Bool.and_false, Bool.false_or, Bool.xor_false, hsw, Nat.div_add_mod]
        · have hsw : JJ i j (t/8) = t/8 + dIdx := by unfold JJ; rw [hi', hj']; simp only [Bool.true_eq_false, ↓reduceIte]; rfl
          rw [hnot_shl (Or.inl hj'), decide_eq_true ⟨hlt, rfl, rfl⟩, Bool.and_true, Bool.or_false,
              ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hsw]; congr 1; omega
        · have hsw : JJ i j (t/8) = t/8 - dIdx := by unfold JJ; rw [hi', hj']; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          have hge : 8*dIdx ≤ t := by have VD := (zf4_6 hj').1; have hdle := Nat.sub_lt (Nat.two_pow_pos j) (Nat.two_pow_pos i); omega
          have hlt2 : t/8 - dIdx < 2^N := by rw [← hsw]; exact zf7_6 hij hjN hlt
          have hj2 : (t/8 - dIdx).testBit j = false := by have := zbd6 (idx:=t/8) hij j; rw [hsw, if_neg (by omega), if_pos rfl, hi'] at this; exact this
          have hi2 : (t/8 - dIdx).testBit i = true := by have := zbd6 (idx:=t/8) hij i; rw [hsw, if_pos rfl, hj'] at this; exact this
          have hsub_div : (t - 8*dIdx)/8 = t/8 - dIdx := by omega
          rw [decide_eq_false (by simp [hj', hi']), Bool.and_false, Bool.false_or, decide_eq_true hge, Bool.true_and,
              hsub_div, decide_eq_true ⟨hlt2, hj2, hi2⟩, Bool.and_true, show 8*dIdx+(t - 8*dIdx) = t by omega,
              Bool.xor_comm (x.testBit (t - 8*dIdx)) (x.testBit t), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hsw]; congr 1; omega
        · have hsw : JJ i j (t/8) = t/8 := by unfold JJ; rw [hi', hj']; rfl
          rw [hnot_shl (Or.inr hi'), decide_eq_false (by simp [hj', hi']), Bool.and_false, Bool.false_or, Bool.xor_false, hsw, Nat.div_add_mod]
      · rw [if_neg hlt]
        have hxF : x.testBit t = false := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        have h1 : decide (t/8 < 2^N ∧ (t/8).testBit j = false ∧ (t/8).testBit i = true) = false := by
          rw [decide_eq_false_iff_not]; intro h; exact hlt h.1
        have h2 : (decide (8*dIdx ≤ t) && ((x.testBit (t - 8*dIdx) ^^ x.testBit (8*dIdx+(t - 8*dIdx))) &&
            decide ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true))) = false := by
          by_cases hge : 8*dIdx ≤ t
          · rw [decide_eq_true hge, Bool.true_and]
            have hne : ¬ ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true) := by
              rintro ⟨hl', hj', hi'⟩
              have he : JJ i j ((t - 8*dIdx)/8) = t/8 := by unfold JJ; rw [hi', hj']; simp only [Bool.true_eq_false, ↓reduceIte]; dsimp [dIdx]; omega
              exact hlt (he ▸ zf7_6 hij hjN hl')
            rw [decide_eq_false hne, Bool.and_false]
          · rw [decide_eq_false hge, Bool.false_and]
        rw [hxF, h1, h2, Bool.and_false, Bool.or_false]; rfl
    refine ⟨?_, fun t ht => by rw [U9 t, if_pos (by omega)]⟩
    by_contra! hge
    obtain ⟨q, hq⟩ := zgS6 (show Fn (δ, m01) x / 2^(8*2^N) ≠ 0 by have := Nat.div_pos hge (Nat.two_pow_pos _); omega)
    have htb : (Fn (δ, m01) x).testBit (8*2^N+q) = true := by
      rwa [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
    rw [U9, if_neg (by omega)] at htb; cases htb

theorem zmb6 {N:ℕ} (swaps:List (ℕ × ℕ)) (hsw : ∀ s ∈ swaps, s.1 < s.2 ∧ s.2 < N) :
    ∀ idx < 2^N, In swaps idx < 2^N := by
  induction swaps with
  | nil => intro idx h; exact h
  | cons s rest ih => intro idx zE; have hs := hsw s List.mem_cons_self; exact zf7_6 hs.1 hs.2 (ih (fun t ht => hsw t (List.mem_cons_of_mem _ ht)) idx zE)

theorem zmc6 (swaps:List (ℕ × ℕ)) (hsw : ∀ s ∈ swaps, s.1 < s.2) (idx:ℕ) :
    ∀ p, (In swaps idx).testBit p = idx.testBit (IQ swaps p) := by
  induction swaps with
  | nil => intro p; rfl
  | cons s rest ih =>
    intro p; have hs := hsw s List.mem_cons_self; have hr := ih (fun t ht => hsw t (List.mem_cons_of_mem _ ht))
    unfold In IQ at hr ⊢; rw [List.foldr_cons, List.foldl_cons, zbd6 hs p]
    split_ifs <;> [exact hr s.2; exact hr s.1; exact hr p]

theorem zma6 {N:ℕ} (swaps:List (ℕ × ℕ)) (hsw : ∀ s ∈ swaps, s.1 < s.2 ∧ s.2 < N) :
    ∀ p, N ≤ p → IQ swaps p = p := by
  induction swaps with
  | nil => intro p _; rfl
  | cons s rest ih =>
    intro p hp; have hs := hsw s List.mem_cons_self
    unfold IQ; rw [List.foldl_cons, if_neg (by omega), if_neg (by omega)]
    exact ih (fun t ht => hsw t (List.mem_cons_of_mem _ ht)) p hp

theorem zs5_6 {N:ℕ} (swaps:List (ℕ × ℕ)) (hsw : ∀ s ∈ swaps, s.1 < s.2 ∧ s.2 < N) :
    ∀ x < 2^(8*2^N), Vy (swaps.map (fun s => KG N s.1 s.2)) x < 2^(8*2^N) ∧
      ∀ t < 8*2^N, (Vy (swaps.map (fun s => KG N s.1 s.2)) x).testBit t = x.testBit (8*In swaps (t/8) + t % 8) := by
  induction swaps with
  | nil => intro x hx; exact ⟨hx, fun t _ => by simp [Vy, In, Nat.div_add_mod]⟩
  | cons s rest ih =>
    intro x hx; have hs := hsw s List.mem_cons_self
    obtain ⟨hy_lt, hy_bits⟩ := zs6_6 hs.1 hs.2 hx
    obtain ⟨hres_lt, hres_bits⟩ := ih (fun t ht => hsw t (List.mem_cons_of_mem _ ht)) _ hy_lt
    refine ⟨hres_lt, fun t ht => ?_⟩
    rw [List.map_cons, Vy, hres_bits t ht]
    have hidx_lt := zmb6 rest (fun q hq => hsw q (List.mem_cons_of_mem _ hq)) (t/8) (by omega)
    rw [hy_bits _ (by omega), show (8*In rest (t/8)+t % 8)/8 = In rest (t/8) by omega,
        show (8*In rest (t/8)+t % 8) % 8 = t % 8 by omega]; rfl

theorem testBit_pair6 (k a b p:ℕ) (hb : b < 2^k) :
    (a*2^k + b).testBit p = if p < k then b.testBit p else a.testBit (p - k) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hp : p < k
  · rw [if_pos hp, show 2^k = 2^p*2^(k - p) by rw [← pow_add, show p+(k - p) = k by omega],
        show a*(2^p*2^(k - p)) = 2^p*(a*2^(k - p)) by ring, Nat.mul_add_div (Nat.two_pow_pos p)]
    have hev : (a*2^(k - p)) % 2 = 0 := by rw [show k - p = (k - p - 1)+1 by omega, pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [Nat.and_comm, Nat.and_one_is_mod, Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod, ← Nat.and_one_is_mod, Nat.and_comm, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
  · rw [if_neg hp, show 2^p = 2^k*2^(p - k) by rw [← pow_add, show k+(p - k) = p by omega],
        ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2^k), Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero,
        ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]

theorem zga6 (a b:ℕ) (swaps:List (ℕ × ℕ))
    (hsw : ∀ s ∈ swaps, s.1 < s.2 ∧ s.2 < a+b)
    (hrot : ∀ p : Fin (a+b), IQ swaps p.val = if p.val < b then p.val+a else p.val - b)
    (f : ℕ → ℕ) (hf : ∀ r < 2^a, f r < 2^(8*2^b)) :
    Vy (swaps.map (fun s => KG (a+b) s.1 s.2)) (word (2^(8*2^b)) (2^a) f) =
      word (2^(8*2^a)) (2^b) (fun c => word (2^8) (2^a) (fun r => (f r >>> (8*c)) % 256)) := by
  have h2a_pos := Nat.two_pow_pos a
  have h2b_pos := Nat.two_pow_pos b
  have h8a_pos : 0 < 8*2^a := by positivity
  have h8b_pos : 0 < 8*2^b := by positivity
  have hmul_ab : (2^(8*2^b))^(2^a) = 2^(8*2^(a+b)) := by rw [← pow_mul, show 8*2^b*2^a = 8*(2^a*2^b) by ring, ← pow_add]
  have hmul_ba : (2^(8*2^a))^(2^b) = 2^(8*2^(a+b)) := by rw [← pow_mul, show 8*2^a*2^b = 8*(2^a*2^b) by ring, ← pow_add]
  have hx_lt : word (2^(8*2^b)) (2^a) f < 2^(8*2^(a+b)) := by rw [← hmul_ab]; exact QD _ _ f (Nat.two_pow_pos _) hf
  have hg_lt : ∀ c < 2^b, word (2^8) (2^a) (fun r => (f r >>> (8*c)) % 256) < 2^(8*2^a) := fun c _ => by
    have h1 := QD (2^8) (2^a) (fun r => (f r >>> (8*c)) % 256) (by decide) (fun r _ => Nat.mod_lt _ (by decide)); rwa [← pow_mul] at h1
  have hrhs_lt : word (2^(8*2^a)) (2^b) (fun c => word (2^8) (2^a) (fun r => (f r >>> (8*c)) % 256)) < 2^(8*2^(a+b)) := by
    rw [← hmul_ba]; exact QD _ _ _ (Nat.two_pow_pos _) hg_lt
  obtain ⟨hlhs_lt, hbits⟩ := zs5_6 swaps hsw _ hx_lt
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 8*2^(a+b)
  · rw [hbits t ht]
    set c := (t/8)/2^a; set r := (t/8) % 2^a
    have hc : c < 2^b := by dsimp [c]; rw [Nat.div_lt_iff_lt_mul h2a_pos, Nat.mul_comm, ← pow_add]; omega
    have hr : r < 2^a := Nat.mod_lt _ h2a_pos
    have hidx_eq : t/8 = c*2^a + r := by dsimp [c, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have hsw_rot : In swaps (t/8) = r*2^b + c := by
      rw [hidx_eq]; apply Nat.eq_of_testBit_eq; intro p
      rw [zmc6 swaps (fun s hs => (hsw s hs).1), testBit_pair6 b r c p hc]
      by_cases hpab : p < a+b
      · rw [hrot ⟨p, hpab⟩]
        by_cases hpb : p < b
        · rw [if_pos hpb, if_pos hpb, testBit_pair6 a c r (p+a) hr, if_neg (by omega), Nat.add_sub_cancel]
        · rw [if_neg hpb, if_neg hpb, testBit_pair6 a c r (p - b) hr, if_pos (by omega)]
      · rw [zma6 swaps hsw p (by omega), if_neg (by omega), testBit_pair6 a c r p hr, if_neg (by omega)]
        rw [Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [hsw_rot, QI h8b_pos _ hf, QI h8a_pos _ hg_lt]
    have hd1 : (8*(r*2^b+c)+t % 8)/(8*2^b) = r := by
      have : 8*(r*2^b+c)+t % 8 = (8*2^b)*r + (8*c+t % 8) := by ring
      rw [this, Nat.mul_add_div h8b_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hm1 : (8*(r*2^b+c)+t % 8) % (8*2^b) = 8*c + t % 8 := by
      have : 8*(r*2^b+c)+t % 8 = (8*2^b)*r + (8*c+t % 8) := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hd2 : t/(8*2^a) = c := by rw [← Nat.div_div_eq_div_mul]
    have hm2 : t % (8*2^a) = 8*r + t % 8 := by
      have h1 : t = (8*2^a)*c + (8*r+t % 8) := by
        calc t = 8*(t/8)+t % 8 := (Nat.div_add_mod t 8).symm
          _ = 8*(c*2^a+r)+t % 8 := by rw [hidx_eq]
          _ = (8*2^a)*c+(8*r+t % 8) := by ring
      conv_lhs => rw [h1]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hd1, hm1, hd2, hm2, decide_eq_true hr, decide_eq_true hc, Bool.true_and, Bool.true_and,
        QI (by decide:0 < 8) (fun i => (f i >>> (8*c)) % 256) (fun i _ => Nat.mod_lt _ (by decide)),
        show (8*r+t % 8)/8 = r by omega, show (8*r+t % 8) % 8 = t % 8 by omega,
        decide_eq_true hr, Bool.true_and, show (256:ℕ) = 2^8 by decide,
        Nat.testBit_mod_two_pow, decide_eq_true (by omega:t % 8 < 8), Bool.true_and, Nat.testBit_shiftRight]
  · rw [Nat.testBit_lt_two_pow (hlhs_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hrhs_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem zkj6 (k b:ℕ) :
    (List.range (k+1)).map (fun j => b.testBit (k - j)) =
      b.testBit k :: (List.range k).map (fun j => (b % 2^k).testBit (k - 1 - j)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.sub_zero, Function.comp_def]
  congr 1; apply List.map_congr_left; intro j hj; have hlt := List.mem_range.mp hj
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega:k - 1 - j < k), Bool.true_and, show k - (j+1) = k - 1 - j by omega]

theorem zlf6 {k b:ℕ} (hb : b < 2^(k+1)) : b.testBit k = decide (2^k ≤ b) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt2 : b/2^k < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]; rw [pow_succ'] at hb; omega
  by_cases hge : 2^k ≤ b
  · have hq1 : b/2^k = 1 := by have h1 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega : 1*2^k ≤ b); omega
    rw [hq1, decide_eq_true hge]; rfl
  · rw [Nat.div_eq_of_lt (by omega), decide_eq_false hge]; rfl

theorem zt0_6 (d:ℕ) : ∀ k b, b < 2^k → ∀ g0 g1 g2 : ℕ → ℕ, ∀ t : Kf,
    (∀ c < 2^k, g0 c < 2^(8*2^d)) → (∀ c < 2^k, g1 c < 2^(8*2^d)) → (∀ c < 2^k, g2 c < 2^(8*2^d)) →
    ZO t ((List.range k).map (fun j => b.testBit (k - 1 - j))) = true →
    VH ((List.range k).map (fun j => b.testBit (k - 1 - j)))
      (K2 d k t (word (2^(8*2^d)) (2^k) g0) (word (2^(8*2^d)) (2^k) g1) (word (2^(8*2^d)) (2^k) g2)) =
      g0 b + ((g1 b + (g2 b <<< (8*2^d))) <<< (8*2^d)) := by
  intro k; induction k with
  | zero =>
    intro b hb g0 g1 g2 t _ _ _ hlive
    have hb0 : b = 0 := by omega
    subst hb0
    cases t with
    | dead => simp [ZO] at hlive
    | liveNode _ _ => simp [ZO] at hlive
    | liveLeaf =>
      simp only [List.range_zero, List.map_nil, K2, bindN_eq, VH, word, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.mul_one, Zg, ZP, Nat.shiftLeft_eq]
  | succ k ih =>
    intro b hb g0 g1 g2 t hg0 hg1 hg2 hlive
    have hpath := zkj6 k b; rw [show k+1 - 1 = k by omega] at hlive ⊢; rw [hpath] at hlive ⊢
    cases t with
    | dead => simp [ZO] at hlive
    | liveLeaf => simp [ZO] at hlive
    | liveNode tL tR =>
      have h2k := Nat.two_pow_pos k; have hbitk := zlf6 hb
      set X0 := word (2^(8*2^d)) (2^(k+1)) g0; set X1 := word (2^(8*2^d)) (2^(k+1)) g1; set X2 := word (2^(8*2^d)) (2^(k+1)) g2
      have hhb : Nat.shiftLeft 8 (Nat.add d k) = (8*2^d)*2^k := by simp only [ZP, Zg, Nat.shiftLeft_eq, pow_add]; ring
      have hpow_hb : 2^((8*2^d)*2^k) = (2^(8*2^d))^(2^k) := by rw [pow_mul]
      have hsplit_fn : ∀ (g : ℕ → ℕ), (∀ c < 2^(k+1), g c < 2^(8*2^d)) →
          let X := word (2^(8*2^d)) (2^(k+1)) g
          X >>> ((8*2^d)*2^k) = word (2^(8*2^d)) (2^k) (fun c => g (2^k+c)) ∧
          X - ((X >>> ((8*2^d)*2^k)) <<< ((8*2^d)*2^k)) = word (2^(8*2^d)) (2^k) g := by
        intro g hg; dsimp only
        have hsp : word (2^(8*2^d)) (2^(k+1)) g = word (2^(8*2^d)) (2^k) g + (2^(8*2^d))^(2^k)*word (2^(8*2^d)) (2^k) (fun c => g (2^k+c)) := by
          rw [pow_succ', show 2*2^k = 2^k+2^k by omega, Words.split]
        have hlo_lt := QD (2^(8*2^d)) (2^k) g (Nat.two_pow_pos _) (fun c hc => hg c (by rw [pow_succ']; omega))
        have hhi : word (2^(8*2^d)) (2^(k+1)) g >>> ((8*2^d)*2^k) = word (2^(8*2^d)) (2^k) (fun c => g (2^k+c)) := by
          rw [Nat.shiftRight_eq_div_pow, hpow_hb, hsp, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos _)), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
        refine ⟨hhi, ?_⟩; rw [hhi, Nat.shiftLeft_eq, hpow_hb, Nat.mul_comm _ ((2^(8*2^d))^(2^k))]; conv_lhs => rw [hsp]; exact Nat.add_sub_cancel _ _
      by_cases zbG : (Nat.beq X0 0 && Nat.beq X1 0 && Nat.beq X2 0) = true
      · have h0' := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp zbG).1).1
        have h1' := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp zbG).1).2
        have h2' := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp zbG).2
        have hz_fn : ∀ (g : ℕ → ℕ), (∀ c < 2^(k+1), g c < 2^(8*2^d)) → word (2^(8*2^d)) (2^(k+1)) g = 0 → g b = 0 := fun g hg hW0 => by
          have := Kp (8*2^d) (2^(k+1)) g hg hb; rw [← this, hW0]; simp [ZT]
        have hb0 := hz_fn g0 hg0 h0'; have hb1 := hz_fn g1 hg1 h1'; have hb2 := hz_fn g2 hg2 h2'
        unfold K2; rw [bindN_eq, bindN_eq, bindN_eq, zbG, if_pos rfl]
        have JD : word (2^(8*2^d)) (2^k) (fun _ => 0) = 0 := by simp [word]
        cases htb : b.testBit k
        · rw [htb] at hlive; dsimp only [ZO] at hlive; rw [VH, ← JD, ih (b % 2^k) (Nat.mod_lt _ h2k) (fun _ => 0) (fun _ => 0) (fun _ => 0) tL (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) hlive, hb0, hb1, hb2]
        · rw [htb] at hlive; dsimp only [ZO] at hlive; rw [VH, ← JD, ih (b % 2^k) (Nat.mod_lt _ h2k) (fun _ => 0) (fun _ => 0) (fun _ => 0) tR (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) hlive, hb0, hb1, hb2]
      · have hbf : (Nat.beq X0 0 && Nat.beq X1 0 && Nat.beq X2 0) = false := Bool.eq_false_iff.mpr zbG
        unfold K2; rw [bindN_eq, bindN_eq, bindN_eq, hbf, if_neg Bool.false_ne_true]; simp only [bindN_eq, hhb, Qv, ZP, ZN]
        have hs0 := hsplit_fn g0 hg0; have hs1 := hsplit_fn g1 hg1; have hs2 := hsplit_fn g2 hg2
        cases htb : b.testBit k
        · rw [htb] at hlive; dsimp only [ZO] at hlive
          have hblt : b < 2^k := by rw [hbitk] at htb; by_contra! hge; rw [decide_eq_true hge] at htb; cases htb
          have htne : tL.isDead = false := by cases tL <;> simp_all [ZO, Kf.isDead]
          rw [VH, htne, if_neg Bool.false_ne_true, hs0.2, hs1.2, hs2.2,
              ih (b % 2^k) (Nat.mod_lt _ h2k) g0 g1 g2 tL (fun c hc => hg0 c (by rw [pow_succ']; omega)) (fun c hc => hg1 c (by rw [pow_succ']; omega)) (fun c hc => hg2 c (by rw [pow_succ']; omega)) hlive, Nat.mod_eq_of_lt hblt]
        · rw [htb] at hlive; dsimp only [ZO] at hlive
          have hbge : 2^k ≤ b := by rw [hbitk] at htb; exact of_decide_eq_true htb
          have hbmod : b % 2^k = b - 2^k := by
            have hbeq : b = (b - 2^k) + 2^k := by omega
            conv_lhs => rw [hbeq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ'] at hb; omega)]
          have htne : tR.isDead = false := by cases tR <;> simp_all [ZO, Kf.isDead]
          rw [VH, htne, if_neg Bool.false_ne_true, hs0.1, hs1.1, hs2.1,
              ih (b % 2^k) (Nat.mod_lt _ h2k) (fun c => g0 (2^k+c)) (fun c => g1 (2^k+c)) (fun c => g2 (2^k+c)) tR (fun c hc => hg0 (2^k+c) (by rw [pow_succ']; omega)) (fun c hc => hg1 (2^k+c) (by rw [pow_succ']; omega)) (fun c hc => hg2 (2^k+c) (by rw [pow_succ']; omega)) hlive, hbmod, Nat.add_sub_cancel' hbge]

theorem zk8_6 {w N M:ℕ} (f:ℕ → ℕ) (hf : ∀ i < N+M, f i < 2^w) :
    Nat.land (word (2^w) (N+M) f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w N)) 1) = word (2^w) N f ∧
    Nat.shiftRight (word (2^w) (N+M) f) (w*N) = word (2^w) M (fun i => f (N+i)) := by
  rw [IH6, Zh, Qv]
  have hlo := QD (2^w) N f (Nat.two_pow_pos w) (fun i hi => hf i (by omega))
  have hW := Words.split (2^w) N M f
  exact ⟨by rw [pow_mul, hW, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo],
         by rw [Nat.shiftRight_eq_div_pow, pow_mul, hW, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)), Nat.div_eq_of_lt hlo, Nat.zero_add]⟩

theorem zt6_6 {w N:ℕ} (f:ℕ → ℕ) (hf : ∀ i < 3*N, f i < 2^w) :
    let W := word (2^w) (3*N) f
    Nat.land W (Nat.sub (Nat.shiftLeft 1 (Nat.mul w N)) 1) = word (2^w) N f ∧
    Nat.land (Nat.shiftRight W (w*N)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w N)) 1) = word (2^w) N (fun i => f (N+i)) ∧
    Nat.shiftRight (Nat.shiftRight W (w*N)) (w*N) = word (2^w) N (fun i => f (2*N+i)) := by
  intro W
  have h1 := zk8_6 (w:=w) (N:=N) (M:=N+N) f (fun i hi => hf i (by omega))
  rw [show N+(N+N) = 3*N by omega] at h1
  have h2 := zk8_6 (w:=w) (N:=N) (M:=N) (fun i => f (N+i)) (fun i hi => hf (N+i) (by omega))
  refine ⟨h1.1, by rw [h1.2]; exact h2.1, ?_⟩
  rw [h1.2, h2.2]; apply sum_congr rfl; intro i _; dsimp only; rw [show N+(N+i) = 2*N+i by omega]

theorem zqI6 (N:ℕ) (f:ℕ → ℕ) :
    word (2^8) N f + ((word (2^8) N (fun i => f (N+i)) + (word (2^8) N (fun i => f (2*N+i)) <<< (8*N))) <<< (8*N)) =
    word (2^8) (3*N) f := by
  rw [show 3*N = N+(N+N) by omega, Words.split (2^8) N (N+N), Words.split (2^8) N N,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2^8)^N), Nat.mul_comm _ ((2^8)^N)]
  refine congrArg (word (2^8) N f + (2^8)^N * ·) (congrArg (word (2^8) N (fun i => f (N+i)) + (2^8)^N * ·) ?_)
  apply sum_congr rfl; intro i _; dsimp only; rw [show N+(N+i) = 2*N+i by omega]

theorem zeA6 (a:ℕ) (swaps:List (ℕ × ℕ))
    (hsw : ∀ s ∈ swaps, s.1 < s.2 ∧ s.2 < a+9)
    (hrot : ∀ p : Fin (a+9), IQ swaps p.val = if p.val < 9 then p.val+a else p.val - 9)
    (b:ℕ) (hb : b < 512) (f:ℕ → ℕ) (t:Kf)
    (hf : ∀ r < 3*2^a, f r < 2^4096)
    (hlive : ZO t ((List.range 9).map (fun j => b.testBit (8 - j))) = true) :
    let W := word (2^4096) (3*2^a) f
    let sh := 4096*2^a
    let m := Nat.sub (Nat.shiftLeft 1 (Nat.mul 4096 (2^a))) 1
    let p := swaps.map (fun s => KG (a+9) s.1 s.2)
    VH ((List.range 9).map (fun j => b.testBit (8 - j)))
      (K2 a 9 t (Vy p (Nat.land W m)) (Vy p (Nat.land (Nat.shiftRight W sh) m)) (Vy p (Nat.shiftRight (Nat.shiftRight W sh) sh))) =
      word (2^8) (3*2^a) (fun r => (f r >>> (8*b)) % 256) := by
  intro W sh m p
  have hsp := zt6_6 (w:=4096) (N:=2^a) f hf; dsimp only at hsp
  have h4096 : (4096:ℕ) = 8*2^9 := by decide
  rw [hsp.1, hsp.2.1, hsp.2.2]
  have hf' : ∀ k, (∀ r < 2^a, f (k+r) < 2^(8*2^9)) →
      Vy p (word (2^4096) (2^a) (fun r => f (k+r))) =
        word (2^(8*2^a)) (2^9) (fun c => word (2^8) (2^a) (fun r => (f (k+r) >>> (8*c)) % 256)) := fun k hk => by
    rw [h4096]; exact zga6 a 9 swaps hsw hrot (fun r => f (k+r)) hk
  have hT0 : Vy p (word (2^4096) (2^a) f) = word (2^(8*2^a)) (2^9) (fun c => word (2^8) (2^a) (fun r => (f r >>> (8*c)) % 256)) := by
    rw [h4096]; exact zga6 a 9 swaps hsw hrot f (fun r hr => by rw [← h4096]; exact hf r (by omega))
  have hT1 := hf' (2^a) (fun r hr => by rw [← h4096]; exact hf (2^a+r) (by omega))
  have hT2 := hf' (2*2^a) (fun r hr => by rw [← h4096]; exact hf (2*2^a+r) (by omega))
  rw [hT0, hT1, hT2]
  have hgb : ∀ (g:ℕ → ℕ), ∀ c < 2^9, word (2^8) (2^a) (fun r => (g r >>> (8*c)) % 256) < 2^(8*2^a) := fun g c _ => by
    have h1 := QD (2^8) (2^a) (fun r => (g r >>> (8*c)) % 256) (by decide) (fun r _ => Nat.mod_lt _ (by decide)); rwa [← pow_mul] at h1
  have hlive' : ZO t ((List.range 9).map (fun j => b.testBit (9 - 1 - j))) = true := by simpa only [show 9 - 1 = 8 by decide] using hlive
  have hsl := zt0_6 a 9 b (by omega)
    (fun c => word (2^8) (2^a) (fun r => (f r >>> (8*c)) % 256))
    (fun c => word (2^8) (2^a) (fun r => (f (2^a+r) >>> (8*c)) % 256))
    (fun c => word (2^8) (2^a) (fun r => (f (2*2^a+r) >>> (8*c)) % 256))
    t (hgb f) (hgb (fun r => f (2^a+r))) (hgb (fun r => f (2*2^a+r))) hlive'
  rw [show 9 - 1 = 8 by decide] at hsl; rw [hsl]; exact zqI6 (2^a) (fun r => (f r >>> (8*b)) % 256)

theorem zeb6 : (∀ s ∈ EU, s.1 < s.2 ∧ s.2 < 12+9) ∧ (∀ p : Fin (12+9), IQ EU p.val = if p.val < 9 then p.val+12 else p.val - 9) := by decide
theorem zld6 : (∀ s ∈ zcF, s.1 < s.2 ∧ s.2 < 11+9) ∧ (∀ p : Fin (11+9), IQ zcF p.val = if p.val < 9 then p.val+11 else p.val - 9) := by decide
theorem zlc6 : (∀ s ∈ zcE, s.1 < s.2 ∧ s.2 < 10+9) ∧ (∀ p : Fin (10+9), IQ zcE p.val = if p.val < 9 then p.val+10 else p.val - 9) := by decide

noncomputable def kf_W1 : Kf := (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) .dead)) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .dead .liveLeaf) .dead))) (.liveNode (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) .dead)) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .dead .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode .dead (.liveNode (.liveNode .dead .liveLeaf) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .dead .liveLeaf))) (.liveNode .dead (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) .dead)) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode .dead (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode .dead (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) .dead))) .dead) .dead)) .dead)
noncomputable def kf_W2a : Kf := (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode .dead (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) .dead) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .liveLeaf)) (.liveNode .dead (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .dead .liveLeaf)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .liveLeaf) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .liveLeaf))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .dead .liveLeaf)) (.liveNode (.liveNode .dead .liveLeaf) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)))) (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead)) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead)))))) (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) (.liveNode (.liveNode .liveLeaf .dead) .dead))) (.liveNode (.liveNode (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead)) (.liveNode .dead (.liveNode .liveLeaf .dead))) (.liveNode (.liveNode (.liveNode .liveLeaf .dead) .dead) (.liveNode (.liveNode .liveLeaf .dead) (.liveNode .liveLeaf .dead))))) (.liveNode (.liveNode (.liveNode (.liveNode .dead (.liveNode .liveLeaf .dead)) .dead) .dead) .dead)))))

end BaseSieve64

end
