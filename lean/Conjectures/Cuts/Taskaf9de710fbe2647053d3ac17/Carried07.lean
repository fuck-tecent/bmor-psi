import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried06

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace BaseSieve
open Finset Words Edges Tiles TilesChecked IntegerBin LogShort AtomTuples BinTransfer CoarseShort Center ShiftPack WheelSheets FoldCore EdgeTable

noncomputable def Qn {α:Type} (n:ℕ) (f:ℕ → α):α:=f n
noncomputable def VN {α:Type} (n:ℕ) (f:ℕ → α):Qn n f = f n:=rfl
noncomputable def Vk (s z:ℕ):ℕ:=Qn z fun z =>(Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 17))) 0xffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 19))) 0xffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 21))) 0xffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 23))) 0xffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 25))) 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 27))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 32))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 33))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 36))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 40))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 44))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 48))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 56))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 60))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 448)) 384)) 352)) 320)) 288)) 264)) 256)) 216)) 200)) 184)) 168)) 152)) 136))
noncomputable def Jj (s z:ℕ):ℕ:=Qn z fun z =>(Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 29))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 31))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 35))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 39))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 45))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 52))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 64))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 416)) 360)) 312)) 280)) 248)) 232))
noncomputable def JY (s z:ℕ):ℕ:=Qn z fun z =>(Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 37))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 41))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 43))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 47))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 49))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 51))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 55))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 57))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 63))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 456)) 440)) 408)) 392)) 376)) 344)) 328)) 296))
noncomputable def J8 (s z:ℕ):ℕ:=Qn z fun z =>(Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 53))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 59))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 61))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 65))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 67))) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) 520)) 488)) 472)) 424))
noncomputable def VC {w v x y:ℕ} (hx:x < 2^w) (hy:y < 2^v) :
    x+(y <<< w) < 2^(w+v):=by
  rw [Nat.shiftLeft_eq,pow_add,Nat.mul_comm (2^w)]
  calc
    x+y*2^w < 2^w+y*2^w:=Nat.add_lt_add_right hx _
    _ = (y+1)*2^w:=by ring
    _ ≤ 2^v*2^w:=Nat.mul_le_mul_right _ hy
noncomputable def zz {w x y:ℕ} (hx:x < 2^w) :
    (x+(y <<< w)) % 2^w = x ∧ (x+(y <<< w)) >>> w = y:=by
  rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt hx,Nat.zero_add]
  exact ⟨rfl,rfl⟩
noncomputable def Zk (x a b:ℕ):x >>> (a+b) = (x >>> a) >>> b:=by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    pow_add,← Nat.div_div_eq_div_mul]
noncomputable def zv {q w s z:ℕ} (hq:0 < q) (hw:8*q ≤ w) :
    zn q s z < 2^w:=by
  unfold zn
  simp only [ZN,Zh,Kc,ZP,Nat.one_shiftLeft]
  have Qo:0 < 2^(8*q) - 1:=Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  exact (Nat.mod_lt _ Qo).trans_le ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hw))
noncomputable def KC (s z:ℕ):Vk s z = (zn 17 s z+((zn 19 s z+((zn 21 s z+((zn 23 s z+((zn 25 s z+((zn 27 s z+((zn 32 s z+((zn 33 s z+((zn 36 s z+((zn 40 s z+((zn 44 s z+((zn 48 s z+((zn 56 s z+(zn 60 s z <<< 448)) <<< 384)) <<< 352)) <<< 320)) <<< 288)) <<< 264)) <<< 256)) <<< 216)) <<< 200)) <<< 184)) <<< 168)) <<< 152)) <<< 136)):=by unfold Vk; rw [VN]; rfl
noncomputable def zeG (s:ℕ):Vk s 0 = 0:=by
  rw [KC]; simp only [zn,ZP,Kc,Nat.zero_shiftLeft,Nat.zero_mod,Nat.zero_add]
noncomputable def zn3 (s z:ℕ):Vk s z < 2^4096:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  have h_9:zn 40 s z < 2^320:=zv (by decide) (by decide)
  have h_10:zn 44 s z < 2^352:=zv (by decide) (by decide)
  have h_11:zn 48 s z < 2^384:=zv (by decide) (by decide)
  have h_12:zn 56 s z < 2^448:=zv (by decide) (by decide)
  have h_13:zn 60 s z < 2^728:=zv (by decide) (by decide)
  rw [show (4096:ℕ) = (136+(152+(168+(184+(200+(216+(256+(264+(288+(320+(352+(384+(448+728))))))))))))) by decide]
  exact (VC h_0 (VC h_1 (VC h_2 (VC h_3 (VC h_4 (VC h_5 (VC h_6 (VC h_7 (VC h_8 (VC h_9 (VC h_10 (VC h_11 (VC h_12 h_13)))))))))))))
noncomputable def znP (s z:ℕ):(Vk s z >>> 0) % 2^136 = zn 17 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz h_0).1
noncomputable def znQ (s z:ℕ):(Vk s z >>> 136) % 2^152 = zn 19 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  rw [(zz h_0).2]
  exact (zz h_1).1
noncomputable def znR (s z:ℕ):(Vk s z >>> 288) % 2^168 = zn 21 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  rw [show (288:ℕ) = (136+152) by decide]
  rw [Zk,(zz h_0).2]
  rw [(zz h_1).2]
  exact (zz h_2).1
noncomputable def znS (s z:ℕ):(Vk s z >>> 456) % 2^184 = zn 23 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  rw [show (456:ℕ) = (136+(152+168)) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [(zz h_2).2]
  exact (zz h_3).1
noncomputable def znT (s z:ℕ):(Vk s z >>> 640) % 2^200 = zn 25 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  rw [show (640:ℕ) = (136+(152+(168+184))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [(zz h_3).2]
  exact (zz h_4).1
noncomputable def znU (s z:ℕ):(Vk s z >>> 840) % 2^216 = zn 27 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  rw [show (840:ℕ) = (136+(152+(168+(184+200)))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [(zz h_4).2]
  exact (zz h_5).1
noncomputable def znV (s z:ℕ):(Vk s z >>> 1056) % 2^256 = zn 32 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  rw [show (1056:ℕ) = (136+(152+(168+(184+(200+216))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [(zz h_5).2]
  exact (zz h_6).1
noncomputable def znW (s z:ℕ):(Vk s z >>> 1312) % 2^264 = zn 33 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  rw [show (1312:ℕ) = (136+(152+(168+(184+(200+(216+256)))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [(zz h_6).2]
  exact (zz h_7).1
noncomputable def znX (s z:ℕ):(Vk s z >>> 1576) % 2^288 = zn 36 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  rw [show (1576:ℕ) = (136+(152+(168+(184+(200+(216+(256+264))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [(zz h_7).2]
  exact (zz h_8).1
noncomputable def znY (s z:ℕ):(Vk s z >>> 1864) % 2^320 = zn 40 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  have h_9:zn 40 s z < 2^320:=zv (by decide) (by decide)
  rw [show (1864:ℕ) = (136+(152+(168+(184+(200+(216+(256+(264+288)))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [Zk,(zz h_7).2]
  rw [(zz h_8).2]
  exact (zz h_9).1
noncomputable def znZ (s z:ℕ):(Vk s z >>> 2184) % 2^352 = zn 44 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  have h_9:zn 40 s z < 2^320:=zv (by decide) (by decide)
  have h_10:zn 44 s z < 2^352:=zv (by decide) (by decide)
  rw [show (2184:ℕ) = (136+(152+(168+(184+(200+(216+(256+(264+(288+320))))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [Zk,(zz h_7).2]
  rw [Zk,(zz h_8).2]
  rw [(zz h_9).2]
  exact (zz h_10).1
noncomputable def zn0 (s z:ℕ):(Vk s z >>> 2536) % 2^384 = zn 48 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  have h_9:zn 40 s z < 2^320:=zv (by decide) (by decide)
  have h_10:zn 44 s z < 2^352:=zv (by decide) (by decide)
  have h_11:zn 48 s z < 2^384:=zv (by decide) (by decide)
  rw [show (2536:ℕ) = (136+(152+(168+(184+(200+(216+(256+(264+(288+(320+352)))))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [Zk,(zz h_7).2]
  rw [Zk,(zz h_8).2]
  rw [Zk,(zz h_9).2]
  rw [(zz h_10).2]
  exact (zz h_11).1
noncomputable def zn1 (s z:ℕ):(Vk s z >>> 2920) % 2^448 = zn 56 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  have h_9:zn 40 s z < 2^320:=zv (by decide) (by decide)
  have h_10:zn 44 s z < 2^352:=zv (by decide) (by decide)
  have h_11:zn 48 s z < 2^384:=zv (by decide) (by decide)
  have h_12:zn 56 s z < 2^448:=zv (by decide) (by decide)
  rw [show (2920:ℕ) = (136+(152+(168+(184+(200+(216+(256+(264+(288+(320+(352+384))))))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [Zk,(zz h_7).2]
  rw [Zk,(zz h_8).2]
  rw [Zk,(zz h_9).2]
  rw [Zk,(zz h_10).2]
  rw [(zz h_11).2]
  exact (zz h_12).1
noncomputable def zn2 (s z:ℕ):(Vk s z >>> 3368) % 2^480 = zn 60 s z:=by
  rw [KC]
  have h_0:zn 17 s z < 2^136:=zv (by decide) (by decide)
  have h_1:zn 19 s z < 2^152:=zv (by decide) (by decide)
  have h_2:zn 21 s z < 2^168:=zv (by decide) (by decide)
  have h_3:zn 23 s z < 2^184:=zv (by decide) (by decide)
  have h_4:zn 25 s z < 2^200:=zv (by decide) (by decide)
  have h_5:zn 27 s z < 2^216:=zv (by decide) (by decide)
  have h_6:zn 32 s z < 2^256:=zv (by decide) (by decide)
  have h_7:zn 33 s z < 2^264:=zv (by decide) (by decide)
  have h_8:zn 36 s z < 2^288:=zv (by decide) (by decide)
  have h_9:zn 40 s z < 2^320:=zv (by decide) (by decide)
  have h_10:zn 44 s z < 2^352:=zv (by decide) (by decide)
  have h_11:zn 48 s z < 2^384:=zv (by decide) (by decide)
  have h_12:zn 56 s z < 2^448:=zv (by decide) (by decide)
  have h_13:zn 60 s z < 2^480:=zv (by decide) (by decide)
  rw [show (3368:ℕ) = (136+(152+(168+(184+(200+(216+(256+(264+(288+(320+(352+(384+448)))))))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [Zk,(zz h_7).2]
  rw [Zk,(zz h_8).2]
  rw [Zk,(zz h_9).2]
  rw [Zk,(zz h_10).2]
  rw [Zk,(zz h_11).2]
  rw [(zz h_12).2]
  exact Nat.mod_eq_of_lt h_13
noncomputable def I1 (s z:ℕ):Jj s z = (zn 29 s z+((zn 31 s z+((zn 35 s z+((zn 39 s z+((zn 45 s z+((zn 52 s z+(zn 64 s z <<< 416)) <<< 360)) <<< 312)) <<< 280)) <<< 248)) <<< 232)):=by unfold Jj; rw [VN]; rfl
noncomputable def zoc (s:ℕ):Jj s 0 = 0:=by
  rw [I1]; simp only [zn,ZP,Kc,Nat.zero_shiftLeft,Nat.zero_mod,Nat.zero_add]
noncomputable def zob (s z:ℕ):Jj s z < 2^4096:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  have h_2:zn 35 s z < 2^280:=zv (by decide) (by decide)
  have h_3:zn 39 s z < 2^312:=zv (by decide) (by decide)
  have h_4:zn 45 s z < 2^360:=zv (by decide) (by decide)
  have h_5:zn 52 s z < 2^416:=zv (by decide) (by decide)
  have h_6:zn 64 s z < 2^2248:=zv (by decide) (by decide)
  rw [show (4096:ℕ) = (232+(248+(280+(312+(360+(416+2248)))))) by decide]
  exact (VC h_0 (VC h_1 (VC h_2 (VC h_3 (VC h_4 (VC h_5 h_6))))))
noncomputable def zn4 (s z:ℕ):(Jj s z >>> 0) % 2^232 = zn 29 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz h_0).1
noncomputable def zn5 (s z:ℕ):(Jj s z >>> 232) % 2^248 = zn 31 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  rw [(zz h_0).2]
  exact (zz h_1).1
noncomputable def zn6 (s z:ℕ):(Jj s z >>> 480) % 2^280 = zn 35 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  have h_2:zn 35 s z < 2^280:=zv (by decide) (by decide)
  rw [show (480:ℕ) = (232+248) by decide]
  rw [Zk,(zz h_0).2]
  rw [(zz h_1).2]
  exact (zz h_2).1
noncomputable def zn7 (s z:ℕ):(Jj s z >>> 760) % 2^312 = zn 39 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  have h_2:zn 35 s z < 2^280:=zv (by decide) (by decide)
  have h_3:zn 39 s z < 2^312:=zv (by decide) (by decide)
  rw [show (760:ℕ) = (232+(248+280)) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [(zz h_2).2]
  exact (zz h_3).1
noncomputable def zn8 (s z:ℕ):(Jj s z >>> 1072) % 2^360 = zn 45 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  have h_2:zn 35 s z < 2^280:=zv (by decide) (by decide)
  have h_3:zn 39 s z < 2^312:=zv (by decide) (by decide)
  have h_4:zn 45 s z < 2^360:=zv (by decide) (by decide)
  rw [show (1072:ℕ) = (232+(248+(280+312))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [(zz h_3).2]
  exact (zz h_4).1
noncomputable def zn9 (s z:ℕ):(Jj s z >>> 1432) % 2^416 = zn 52 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  have h_2:zn 35 s z < 2^280:=zv (by decide) (by decide)
  have h_3:zn 39 s z < 2^312:=zv (by decide) (by decide)
  have h_4:zn 45 s z < 2^360:=zv (by decide) (by decide)
  have h_5:zn 52 s z < 2^416:=zv (by decide) (by decide)
  rw [show (1432:ℕ) = (232+(248+(280+(312+360)))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [(zz h_4).2]
  exact (zz h_5).1
noncomputable def zoa (s z:ℕ):(Jj s z >>> 1848) % 2^512 = zn 64 s z:=by
  rw [I1]
  have h_0:zn 29 s z < 2^232:=zv (by decide) (by decide)
  have h_1:zn 31 s z < 2^248:=zv (by decide) (by decide)
  have h_2:zn 35 s z < 2^280:=zv (by decide) (by decide)
  have h_3:zn 39 s z < 2^312:=zv (by decide) (by decide)
  have h_4:zn 45 s z < 2^360:=zv (by decide) (by decide)
  have h_5:zn 52 s z < 2^416:=zv (by decide) (by decide)
  have h_6:zn 64 s z < 2^512:=zv (by decide) (by decide)
  rw [show (1848:ℕ) = (232+(248+(280+(312+(360+416))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [(zz h_5).2]
  exact Nat.mod_eq_of_lt h_6
noncomputable def Pk (s z:ℕ):JY s z = (zn 37 s z+((zn 41 s z+((zn 43 s z+((zn 47 s z+((zn 49 s z+((zn 51 s z+((zn 55 s z+((zn 57 s z+(zn 63 s z <<< 456)) <<< 440)) <<< 408)) <<< 392)) <<< 376)) <<< 344)) <<< 328)) <<< 296)):=by unfold JY; rw [VN]; rfl
noncomputable def zon (s:ℕ):JY s 0 = 0:=by
  rw [Pk]; simp only [zn,ZP,Kc,Nat.zero_shiftLeft,Nat.zero_mod,Nat.zero_add]
noncomputable def zom (s z:ℕ):JY s z < 2^4096:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  have h_4:zn 49 s z < 2^392:=zv (by decide) (by decide)
  have h_5:zn 51 s z < 2^408:=zv (by decide) (by decide)
  have h_6:zn 55 s z < 2^440:=zv (by decide) (by decide)
  have h_7:zn 57 s z < 2^456:=zv (by decide) (by decide)
  have h_8:zn 63 s z < 2^1056:=zv (by decide) (by decide)
  rw [show (4096:ℕ) = (296+(328+(344+(376+(392+(408+(440+(456+1056)))))))) by decide]
  exact (VC h_0 (VC h_1 (VC h_2 (VC h_3 (VC h_4 (VC h_5 (VC h_6 (VC h_7 h_8))))))))
noncomputable def zod (s z:ℕ):(JY s z >>> 0) % 2^296 = zn 37 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz h_0).1
noncomputable def zoe (s z:ℕ):(JY s z >>> 296) % 2^328 = zn 41 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  rw [(zz h_0).2]
  exact (zz h_1).1
noncomputable def zof (s z:ℕ):(JY s z >>> 624) % 2^344 = zn 43 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  rw [show (624:ℕ) = (296+328) by decide]
  rw [Zk,(zz h_0).2]
  rw [(zz h_1).2]
  exact (zz h_2).1
noncomputable def zog (s z:ℕ):(JY s z >>> 968) % 2^376 = zn 47 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  rw [show (968:ℕ) = (296+(328+344)) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [(zz h_2).2]
  exact (zz h_3).1
noncomputable def zoh (s z:ℕ):(JY s z >>> 1344) % 2^392 = zn 49 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  have h_4:zn 49 s z < 2^392:=zv (by decide) (by decide)
  rw [show (1344:ℕ) = (296+(328+(344+376))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [(zz h_3).2]
  exact (zz h_4).1
noncomputable def zoi (s z:ℕ):(JY s z >>> 1736) % 2^408 = zn 51 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  have h_4:zn 49 s z < 2^392:=zv (by decide) (by decide)
  have h_5:zn 51 s z < 2^408:=zv (by decide) (by decide)
  rw [show (1736:ℕ) = (296+(328+(344+(376+392)))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [(zz h_4).2]
  exact (zz h_5).1
noncomputable def zoj (s z:ℕ):(JY s z >>> 2144) % 2^440 = zn 55 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  have h_4:zn 49 s z < 2^392:=zv (by decide) (by decide)
  have h_5:zn 51 s z < 2^408:=zv (by decide) (by decide)
  have h_6:zn 55 s z < 2^440:=zv (by decide) (by decide)
  rw [show (2144:ℕ) = (296+(328+(344+(376+(392+408))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [(zz h_5).2]
  exact (zz h_6).1
noncomputable def zok (s z:ℕ):(JY s z >>> 2584) % 2^456 = zn 57 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  have h_4:zn 49 s z < 2^392:=zv (by decide) (by decide)
  have h_5:zn 51 s z < 2^408:=zv (by decide) (by decide)
  have h_6:zn 55 s z < 2^440:=zv (by decide) (by decide)
  have h_7:zn 57 s z < 2^456:=zv (by decide) (by decide)
  rw [show (2584:ℕ) = (296+(328+(344+(376+(392+(408+440)))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [(zz h_6).2]
  exact (zz h_7).1
noncomputable def zol (s z:ℕ):(JY s z >>> 3040) % 2^504 = zn 63 s z:=by
  rw [Pk]
  have h_0:zn 37 s z < 2^296:=zv (by decide) (by decide)
  have h_1:zn 41 s z < 2^328:=zv (by decide) (by decide)
  have h_2:zn 43 s z < 2^344:=zv (by decide) (by decide)
  have h_3:zn 47 s z < 2^376:=zv (by decide) (by decide)
  have h_4:zn 49 s z < 2^392:=zv (by decide) (by decide)
  have h_5:zn 51 s z < 2^408:=zv (by decide) (by decide)
  have h_6:zn 55 s z < 2^440:=zv (by decide) (by decide)
  have h_7:zn 57 s z < 2^456:=zv (by decide) (by decide)
  have h_8:zn 63 s z < 2^504:=zv (by decide) (by decide)
  rw [show (3040:ℕ) = (296+(328+(344+(376+(392+(408+(440+456))))))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [Zk,(zz h_3).2]
  rw [Zk,(zz h_4).2]
  rw [Zk,(zz h_5).2]
  rw [Zk,(zz h_6).2]
  rw [(zz h_7).2]
  exact Nat.mod_eq_of_lt h_8
noncomputable def Eb (s z:ℕ):J8 s z = (zn 53 s z+((zn 59 s z+((zn 61 s z+((zn 65 s z+(zn 67 s z <<< 520)) <<< 488)) <<< 472)) <<< 424)):=by unfold J8; rw [VN]; rfl
noncomputable def zou (s:ℕ):J8 s 0 = 0:=by
  rw [Eb]; simp only [zn,ZP,Kc,Nat.zero_shiftLeft,Nat.zero_mod,Nat.zero_add]
noncomputable def zot (s z:ℕ):J8 s z < 2^4096:=by
  rw [Eb]
  have h_0:zn 53 s z < 2^424:=zv (by decide) (by decide)
  have h_1:zn 59 s z < 2^472:=zv (by decide) (by decide)
  have h_2:zn 61 s z < 2^488:=zv (by decide) (by decide)
  have h_3:zn 65 s z < 2^520:=zv (by decide) (by decide)
  have h_4:zn 67 s z < 2^2192:=zv (by decide) (by decide)
  rw [show (4096:ℕ) = (424+(472+(488+(520+2192)))) by decide]
  exact (VC h_0 (VC h_1 (VC h_2 (VC h_3 h_4))))
noncomputable def zoo (s z:ℕ):(J8 s z >>> 0) % 2^424 = zn 53 s z:=by
  rw [Eb]
  have h_0:zn 53 s z < 2^424:=zv (by decide) (by decide)
  rw [Nat.shiftRight_zero]
  exact (zz h_0).1
noncomputable def zop (s z:ℕ):(J8 s z >>> 424) % 2^472 = zn 59 s z:=by
  rw [Eb]
  have h_0:zn 53 s z < 2^424:=zv (by decide) (by decide)
  have h_1:zn 59 s z < 2^472:=zv (by decide) (by decide)
  rw [(zz h_0).2]
  exact (zz h_1).1
noncomputable def zoq (s z:ℕ):(J8 s z >>> 896) % 2^488 = zn 61 s z:=by
  rw [Eb]
  have h_0:zn 53 s z < 2^424:=zv (by decide) (by decide)
  have h_1:zn 59 s z < 2^472:=zv (by decide) (by decide)
  have h_2:zn 61 s z < 2^488:=zv (by decide) (by decide)
  rw [show (896:ℕ) = (424+472) by decide]
  rw [Zk,(zz h_0).2]
  rw [(zz h_1).2]
  exact (zz h_2).1
noncomputable def zor (s z:ℕ):(J8 s z >>> 1384) % 2^520 = zn 65 s z:=by
  rw [Eb]
  have h_0:zn 53 s z < 2^424:=zv (by decide) (by decide)
  have h_1:zn 59 s z < 2^472:=zv (by decide) (by decide)
  have h_2:zn 61 s z < 2^488:=zv (by decide) (by decide)
  have h_3:zn 65 s z < 2^520:=zv (by decide) (by decide)
  rw [show (1384:ℕ) = (424+(472+488)) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [(zz h_2).2]
  exact (zz h_3).1
noncomputable def zos (s z:ℕ):(J8 s z >>> 1904) % 2^536 = zn 67 s z:=by
  rw [Eb]
  have h_0:zn 53 s z < 2^424:=zv (by decide) (by decide)
  have h_1:zn 59 s z < 2^472:=zv (by decide) (by decide)
  have h_2:zn 61 s z < 2^488:=zv (by decide) (by decide)
  have h_3:zn 65 s z < 2^520:=zv (by decide) (by decide)
  have h_4:zn 67 s z < 2^536:=zv (by decide) (by decide)
  rw [show (1904:ℕ) = (424+(472+(488+520))) by decide]
  rw [Zk,(zz h_0).2]
  rw [Zk,(zz h_1).2]
  rw [Zk,(zz h_2).2]
  rw [(zz h_3).2]
  exact Nat.mod_eq_of_lt h_4
noncomputable def JU:ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0,s0,_,z =>if Nat.beq z 0 then (0,0,0) else (Vk s0 z,0,0)
  | 1,s0,eW,z =>
    if Nat.beq z 0 then (0,0,0) else
    Qn (Nat.add (Nat.land (Nat.shiftRight eW 32) 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    let w1L:=if Nat.beq zL 0 then 0 else Vk s0 zL
    let w1R:=if Nat.beq zR 0 then 0 else Vk mid zR
    (Nat.add w1L (Nat.shiftLeft w1R 4096),Jj s0 z,0)
  | 2,s0,eW,z =>
    if Nat.beq z 0 then (0,0,0) else
    Qn (Nat.shiftRight eW 64) fun eR =>
    Qn (Nat.add (Nat.land eR 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    match JU 1 s0 (Nat.land eW (Nat.sub (Nat.shiftLeft 1 64) 1)) zL with
    | (w1L,w2L,_) =>
      match JU 1 mid eR zR with
      | (w1R,w2R,_) =>
        (Nat.add w1L (Nat.shiftLeft w1R 8192),
         Nat.add w2L (Nat.shiftLeft w2R 4096),
         J8 s0 z)
  | d+3,s0,eW,z =>
    if Nat.beq z 0 then (0,0,0) else
    Qn (Nat.shiftLeft 1 (Nat.add d 2)) fun n =>
    Qn (Nat.mul 32 n) fun ebits =>
    Qn (Nat.shiftRight eW ebits) fun eR =>
    Qn (Nat.add (Nat.land eR 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    match JU (Nat.add d 2) s0 (Nat.land eW (Nat.sub (Nat.shiftLeft 1 ebits) 1)) zL with
    | (w1L,w2L,w4L) =>
      match JU (Nat.add d 2) mid eR zR with
      | (w1R,w2R,w4R) =>
        (Nat.add w1L (Nat.shiftLeft w1R (Nat.mul 4096 n)),
         Nat.add w2L (Nat.shiftLeft w2R (Nat.mul 2048 n)),
         Nat.add w4L (Nat.shiftLeft w4R (Nat.mul 1024 n)))
noncomputable def Fl:ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,s0,_,z =>if Nat.beq z 0 then 0 else JY s0 z
  | d+1,s0,eW,z =>
    if Nat.beq z 0 then 0 else
    Qn (Nat.shiftLeft 1 d) fun n =>
    Qn (Nat.mul 96 n) fun ebits =>
    Qn (Nat.shiftRight eW ebits) fun eR =>
    Qn (Nat.add (Nat.land eR 4294967295) 1) fun mid =>
    Qn (Nat.mul 8 (Nat.sub mid s0)) fun bits =>
    Qn (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)) fun zL =>
    Qn (Nat.shiftRight z bits) fun zR =>
    Nat.add (Fl d s0 (Nat.land eW (Nat.sub (Nat.shiftLeft 1 ebits) 1)) zL)
      (Nat.shiftLeft (Fl d mid eR zR) (Nat.mul 4096 n))
noncomputable def IH (v k:ℕ):Nat.land v (Nat.sub (Nat.shiftLeft 1 k) 1) = v % 2^k:=by
  simp only [ZN,ZP,Qy,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
noncomputable def FP (v:ℕ):Nat.land v 4294967295 = v % 2^32:=by
  exact IH v 32
noncomputable def Fp {nL nR:ℕ} (a:ℕ → ℕ) (ha:∀ i < nL+nR,a i < 2^32) :
    word (2^32) (nL+nR) a % 2^(32*nL) = word (2^32) nL a ∧
    word (2^32) (nL+nR) a >>> (32*nL) = word (2^32) nR (fun j =>a (nL+j)):=by
  rw [Words.split (2^32) nL nR,pow_mul,Nat.shiftRight_eq_div_pow,pow_mul]
  have hlo:=QD (2^32) nL a (Nat.two_pow_pos 32) (fun i hi =>ha i (by omega))
  exact ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo],
         by rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos 32)),Nat.div_eq_of_lt hlo,Nat.zero_add]⟩
noncomputable def FH {n:ℕ} (a:ℕ → ℕ) (ha:∀ i < n,a i < 2^32) (hn:0 < n) :
    word (2^32) n a % 2^32 = a 0:=by
  simpa only [ZT,Nat.mul_zero,Nat.shiftRight_zero] using Kp 32 n a ha hn
noncomputable def zfI:∀ d (a:ℕ → ℕ),
    (∀ i < 2^d,a i < 2^32) →
    (∀ i j,i ≤ j → j ≤ 2^d → a i ≤ a j) →
    let res:=JU d (a 0+1) (word (2^32) (2^d) a) (Z1 (a 0+1) (a (2^d) - a 0))
    res.1 = word (2^4096) (2^d) (fun i =>Vk (a i+1) (Z1 (a i+1) (a (i+1) - a i))) ∧
    (1 ≤ d → res.2.1 = word (2^4096) (2^(d - 1)) (fun i =>Jj (a (2*i)+1) (Z1 (a (2*i)+1) (a (2*i+2) - a (2*i))))) ∧
    (2 ≤ d → res.2.2 = word (2^4096) (2^(d - 2)) (fun i =>J8 (a (4*i)+1) (Z1 (a (4*i)+1) (a (4*i+4) - a (4*i))))):=by
  intro d
  induction d with
  | zero =>
    intro a _ _
    dsimp only
    unfold JU
    refine ⟨?_,fun h =>by omega,fun h =>by omega⟩
    by_cases hz:Z1 (a 0+1) (a 1 - a 0) = 0
    · have hbt:Nat.beq (Z1 (a 0+1) (a 1 - a 0)) 0 = true:=by rw [hz]; rfl
      rw [show (2^0:ℕ) = 1 by decide,hbt,if_pos rfl]
      simp [word,hz,zeG]
    · have hbf:Nat.beq (Z1 (a 0+1) (a 1 - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
      rw [show (2^0:ℕ) = 1 by decide,hbf,if_neg Bool.false_ne_true]
      simp [word]
  | succ d ih =>
    cases d with
    | zero =>
      intro a ha hmon
      dsimp only; unfold JU
      have h01:=hmon 0 1 (by decide) (by decide)
      have h12:=hmon 1 2 (by decide) (by decide)
      have hlen:a 2 - a 0 = (a 1 - a 0)+(a 2 - a 1):=by omega
      have hss:=za6 (a 0+1) (a 1 - a 0) (a 2 - a 1)
      rw [show a 0+1+(a 1 - a 0) = a 1+1 by omega] at hss
      by_cases hz:Z1 (a 0+1) (a 2 - a 0) = 0
      · have hbt:Nat.beq (Z1 (a 0+1) (a 2 - a 0)) 0 = true:=by rw [hz]; rfl
        rw [show (2^1:ℕ) = 2 by decide,hbt,if_pos rfl]
        have hzL:Z1 (a 0+1) (a 1 - a 0) = 0:=by rw [← hss.1,← hlen,hz,Nat.zero_mod]
        have hzR:Z1 (a 1+1) (a 2 - a 1) = 0:=by rw [← hss.2,← hlen,hz,Nat.zero_shiftRight]
        refine ⟨?_,fun _ =>?_,fun h =>by omega⟩
        · simp [word,Finset.sum_range_succ,hzL,hzR,zeG]
        · simp [word,hz,zoc]
      · have hbf:Nat.beq (Z1 (a 0+1) (a 2 - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
        rw [show (2^1:ℕ) = 2 by decide,hbf,if_neg Bool.false_ne_true]
        simp only [VN,FP,IH]
        simp only [Zg,ZN,Zh,ZP,Qv]
        have hmid:(word (2^32) 2 a >>> 32) % 2^32 = a 1:=by
          have hsp:=(Fp (nL:=1) (nR:=1) a (by simpa using ha)).2
          rw [show 32*1 = 32 by decide] at hsp
          rw [hsp,FH _ (fun i hi =>ha (1+i) (by omega)) (by decide)]
        rw [hmid,show 8*(a 1+1 - (a 0+1)) = 8*(a 1 - a 0) by omega,hlen,hss.1,hss.2]
        have hfb (s0 z0:ℕ):(if Nat.beq z0 0 = true then 0 else Vk s0 z0) = Vk s0 z0:=by
          by_cases h0:z0 = 0
          · subst h0; simp [zeG]
          · have:Nat.beq z0 0 = false:=Bool.eq_false_iff.mpr (fun h =>h0 (Nat.eq_of_beq_eq_true h))
            rw [this,if_neg Bool.false_ne_true]
        rw [hfb,hfb]
        refine ⟨?_,fun _ =>?_,fun h =>by omega⟩
        · simp only [word,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,pow_zero,pow_one,Nat.mul_one,Nat.shiftLeft_eq]
        · simp only [show 1 - 1 = 0 by decide,pow_zero,word,Finset.sum_range_one,pow_zero,Nat.mul_one,Nat.mul_zero,Nat.zero_add,hlen]
    | succ d' =>
      cases d' with
      | zero =>
        intro a ha hmon
        dsimp only; unfold JU
        have h02:=hmon 0 2 (by decide) (by decide)
        have h24:=hmon 2 4 (by decide) (by decide)
        have hlen:a 4 - a 0 = (a 2 - a 0)+(a 4 - a 2):=by omega
        have hss:=za6 (a 0+1) (a 2 - a 0) (a 4 - a 2)
        rw [show a 0+1+(a 2 - a 0) = a 2+1 by omega] at hss
        have hsp:=Fp (nL:=2) (nR:=2) a (by simpa using ha)
        by_cases hz:Z1 (a 0+1) (a 4 - a 0) = 0
        · have hbt:Nat.beq (Z1 (a 0+1) (a 4 - a 0)) 0 = true:=by rw [hz]; rfl
          rw [show (2^2:ℕ) = 4 by decide,hbt,if_pos rfl]
          have hzL:Z1 (a 0+1) (a 2 - a 0) = 0:=by rw [← hss.1,← hlen,hz,Nat.zero_mod]
          have hzR:Z1 (a 2+1) (a 4 - a 2) = 0:=by rw [← hss.2,← hlen,hz,Nat.zero_shiftRight]
          have h1L:=(ih a (fun i hi =>ha i (by omega)) (fun i j h1 h2 =>hmon i j h1 (by omega))).1
          have h1R:=(ih (fun i =>a (2+i)) (fun i hi =>ha (2+i) (by omega)) (fun i j h1 h2 =>hmon (2+i) (2+j) (by omega) (by omega))).1
          have h2L:=(ih a (fun i hi =>ha i (by omega)) (fun i j h1 h2 =>hmon i j h1 (by omega))).2.1 (by decide)
          have h2R:=(ih (fun i =>a (2+i)) (fun i hi =>ha (2+i) (by omega)) (fun i j h1 h2 =>hmon (2+i) (2+j) (by omega) (by omega))).2.1 (by decide)
          rw [show (2^1:ℕ) = 2 by decide,hzL] at h1L h2L
          rw [show (2^1:ℕ) = 2 by decide,Nat.add_zero,show 2+2 = 4 by decide,hzR] at h1R h2R
          rw [show (2^(0+1 - 1):ℕ) = 1 by decide] at h2L
          rw [show (2^(1 - 1):ℕ) = 1 by decide] at h2R
          have hp0 (s0 e0:ℕ):JU 1 s0 e0 0 = (0,0,0):=rfl
          rw [hp0] at h1L h1R h2L h2R
          refine ⟨?_,fun _ =>?_,fun _ =>?_⟩
          · rw [show (4:ℕ) = 2+2 by decide,Words.split (2^4096) 2 2,← h1L]
            have hr:word (2^4096) 2 (fun j =>Vk (a (2+j)+1) (Z1 (a (2+j)+1) (a (2+j+1) - a (2+j)))) = 0:=by
              calc word (2^4096) 2 (fun j =>Vk (a (2+j)+1) (Z1 (a (2+j)+1) (a (2+j+1) - a (2+j))))
                _ = word (2^4096) 2 (fun i =>Vk (a (2+i)+1) (Z1 (a (2+i)+1) (a (2+(i+1)) - a (2+i)))):=by
                    apply sum_congr rfl; intro j _; dsimp only; rw [Nat.add_assoc]
                _ = 0:=h1R.symm
            rw [hr,Nat.mul_zero,Nat.add_zero]
          · rw [show 2 - 1 = 1 by decide,show (2^1:ℕ) = 1+1 by decide,Words.split (2^4096) 1 1,← h2L]
            have hr:word (2^4096) 1 (fun j =>Jj (a (2*(1+j))+1) (Z1 (a (2*(1+j))+1) (a (2*(1+j)+2) - a (2*(1+j))))) = 0:=by
              calc word (2^4096) 1 (fun j =>Jj (a (2*(1+j))+1) (Z1 (a (2*(1+j))+1) (a (2*(1+j)+2) - a (2*(1+j)))))
                _ = word (2^4096) 1 (fun i =>Jj (a (2+2*i)+1) (Z1 (a (2+2*i)+1) (a (2+(2*i+2)) - a (2+2*i)))):=by
                    apply sum_congr rfl; intro j _; dsimp only; rw [show 2*(1+j) = 2+2*j by ring,show 2+2*j+2 = 2+(2*j+2) by ring]
                _ = 0:=h2R.symm
            rw [hr,Nat.mul_zero,Nat.add_zero]
          · simp [word,hz,zou]
        · have hbf:Nat.beq (Z1 (a 0+1) (a 4 - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
          rw [show (2^2:ℕ) = 4 by decide,hbf,if_neg Bool.false_ne_true]
          simp only [VN,FP,IH]
          simp only [Zg,ZN,Zh,ZP,Qv]
          rw [show (2+2:ℕ) = 4 by decide] at hsp
          rw [show (64:ℕ) = 32*2 by decide,hsp.1,hsp.2,
            FH _ (fun i hi =>ha (2+i) (by omega)) (by decide),
            Nat.add_zero,show 8*(a 2+1 - (a 0+1)) = 8*(a 2 - a 0) by omega,
            hlen,hss.1,hss.2]
          have hL:=ih a (fun i hi =>ha i (by omega)) (fun i j h1 h2 =>hmon i j h1 (by omega))
          have hR:=ih (fun i =>a (2+i)) (fun i hi =>ha (2+i) (by omega)) (fun i j h1 h2 =>hmon (2+i) (2+j) (by omega) (by omega))
          rw [show (2^1:ℕ) = 2 by decide] at hL hR
          rw [Nat.add_zero,show 2+2 = 4 by decide] at hR
          refine ⟨?_,fun _ =>?_,fun _ =>?_⟩
          · rw [hL.1,hR.1,show (4:ℕ) = 2+2 by decide,Words.split (2^4096) 2 2,
              Nat.shiftLeft_eq,show (8192:ℕ) = 4096*2 by decide,pow_mul,Nat.mul_comm _ ((2^4096)^2)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only; rw [Nat.add_assoc]
          · rw [hL.2.1 (by decide),hR.2.1 (by decide),show 2 - 1 = 1 by decide,
              show (2^1:ℕ) = 1+1 by decide,Words.split (2^4096) 1 1,
              Nat.shiftLeft_eq,pow_one,Nat.mul_comm _ (2^4096)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only; rw [show 2*(1+j) = 2+2*j by ring,show 2+2*j+2 = 2+(2*j+2) by ring]
          · simp [word,hlen]
      | succ k =>
        intro a ha hmon
        set n:=2^(k+2)
        have hn_pos:0 < n:=Nat.two_pow_pos (k+2)
        have hdim:2^(k+3) = n+n:=by dsimp [n]; rw [pow_succ']; ring
        have h0n:=hmon 0 n (Nat.zero_le _) (by rw [hdim]; omega)
        have hn2:=hmon n (n+n) (by omega) (le_of_eq hdim.symm)
        have hlen:a (n+n) - a 0 = (a n - a 0)+(a (n+n) - a n):=by omega
        have hss:=za6 (a 0+1) (a n - a 0) (a (n+n) - a n)
        rw [show a 0+1+(a n - a 0) = a n+1 by omega] at hss
        have hsp:=Fp (nL:=n) (nR:=n) a (by rwa [← hdim])
        have hL:=ih a (fun i hi =>ha i (by rw [hdim]; omega)) (fun i j h1 h2 =>hmon i j h1 (by rw [hdim]; omega))
        have hR:=ih (fun i =>a (n+i)) (fun i hi =>ha (n+i) (by rw [hdim]; omega)) (fun i j h1 h2 =>hmon (n+i) (n+j) (by omega) (by rw [hdim]; omega))
        dsimp only at hL hR
        simp only [Nat.add_zero] at hR
        dsimp only; unfold JU
        by_cases hz:Z1 (a 0+1) (a (2^(k+3)) - a 0) = 0
        · have hbt:Nat.beq (Z1 (a 0+1) (a (2^(k+3)) - a 0)) 0 = true:=by rw [hz]; rfl
          rw [hbt,if_pos rfl]
          rw [hdim,hlen] at hz
          have hzL:Z1 (a 0+1) (a n - a 0) = 0:=by rw [← hss.1,hz,Nat.zero_mod]
          have hzR:Z1 (a n+1) (a (n+n) - a n) = 0:=by rw [← hss.2,hz,Nat.zero_shiftRight]
          have hp0 (s0 e0:ℕ):JU (k+2) s0 e0 0 = (0,0,0):=by cases k <;> rfl
          rw [hzL,hp0] at hL; rw [hzR,hp0] at hR
          refine ⟨?_,fun _ =>?_,fun _ =>?_⟩
          · rw [hdim,Words.split (2^4096) n n,← hL.1]
            have hr:word (2^4096) n (fun j =>Vk (a (n+j)+1) (Z1 (a (n+j)+1) (a (n+j+1) - a (n+j)))) = 0:=by
              calc word (2^4096) n (fun j =>Vk (a (n+j)+1) (Z1 (a (n+j)+1) (a (n+j+1) - a (n+j))))
                _ = word (2^4096) n (fun i =>Vk (a (n+i)+1) (Z1 (a (n+i)+1) (a (n+(i+1)) - a (n+i)))):=by
                    apply sum_congr rfl; intro j _; dsimp only; rw [Nat.add_assoc]
                _ = 0:=hR.1.symm
            rw [hr,Nat.mul_zero,Nat.add_zero]
          · set n2:=2^(k+1)
            have hd2:2^(k+3 - 1) = n2+n2:=by dsimp [n2]; rw [pow_succ']; ring
            have hn2eq:n = 2*n2:=by dsimp [n,n2]; rw [pow_succ']
            have hL2:=hL.2.1 (by omega)
            change (0,0,0).2.1 = word (2^4096) n2 _ at hL2
            have hR2:=hR.2.1 (by omega)
            change (0,0,0).2.1 = word (2^4096) n2 _ at hR2
            rw [hd2,Words.split (2^4096) n2 n2,← hL2]
            have hr:word (2^4096) n2 (fun j =>Jj (a (2*(n2+j))+1) (Z1 (a (2*(n2+j))+1) (a (2*(n2+j)+2) - a (2*(n2+j))))) = 0:=by
              calc word (2^4096) n2 (fun j =>Jj (a (2*(n2+j))+1) (Z1 (a (2*(n2+j))+1) (a (2*(n2+j)+2) - a (2*(n2+j)))))
                _ = word (2^4096) n2 (fun i =>Jj (a (n+2*i)+1) (Z1 (a (n+2*i)+1) (a (n+(2*i+2)) - a (n+2*i)))):=by
                    apply sum_congr rfl; intro j _; dsimp only
                    rw [show 2*(n2+j) = n+2*j by omega,show n+2*j+2 = n+(2*j+2) by omega]
                _ = 0:=hR2.symm
            rw [hr,Nat.mul_zero,Nat.add_zero]
          · set n4:=2^k
            have hd4:2^(k+3 - 2) = n4+n4:=by dsimp [n4]; rw [show k+3 - 2 = k+1 by omega,pow_succ']; ring
            have hn4eq:n = 4*n4:=by dsimp [n,n4]; rw [pow_succ',pow_succ']; ring
            have hL4:=hL.2.2 (by omega)
            change (0,0,0).2.2 = word (2^4096) n4 _ at hL4
            have hR4:=hR.2.2 (by omega)
            change (0,0,0).2.2 = word (2^4096) n4 _ at hR4
            rw [hd4,Words.split (2^4096) n4 n4,← hL4]
            have hr:word (2^4096) n4 (fun j =>J8 (a (4*(n4+j))+1) (Z1 (a (4*(n4+j))+1) (a (4*(n4+j)+4) - a (4*(n4+j))))) = 0:=by
              calc word (2^4096) n4 (fun j =>J8 (a (4*(n4+j))+1) (Z1 (a (4*(n4+j))+1) (a (4*(n4+j)+4) - a (4*(n4+j)))))
                _ = word (2^4096) n4 (fun i =>J8 (a (n+4*i)+1) (Z1 (a (n+4*i)+1) (a (n+(4*i+4)) - a (n+4*i)))):=by
                    apply sum_congr rfl; intro j _; dsimp only
                    rw [show 4*(n4+j) = n+4*j by omega,show n+4*j+4 = n+(4*j+4) by omega]
                _ = 0:=hR4.symm
            rw [hr,Nat.mul_zero,Nat.add_zero]
        · have hbf:Nat.beq (Z1 (a 0+1) (a (2^(k+3)) - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
          rw [hbf,if_neg Bool.false_ne_true]
          simp only [VN,FP,IH]
          simp only [Zg,ZN,Zh,ZP,Qv,Nat.one_shiftLeft]
          have hn_def:2^(k+2) = n:=rfl
          rw [hdim,hn_def,hsp.1,hsp.2,FH _ (fun i hi =>ha (n+i) (by rw [hdim]; omega)) hn_pos]
          simp only [Nat.add_zero]
          rw [show 8*(a n+1 - (a 0+1)) = 8*(a n - a 0) by omega,hlen,hss.1,hss.2]
          refine ⟨?_,fun _ =>?_,fun _ =>?_⟩
          · rw [hL.1,hR.1,Words.split (2^4096) n n,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^4096)^n)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only; rw [Nat.add_assoc]
          · set n2:=2^(k+1)
            have hd2:2^(k+3 - 1) = n2+n2:=by dsimp [n2]; rw [pow_succ']; ring
            have hn2eq:n = 2*n2:=by dsimp [n,n2]; rw [pow_succ']
            have hL2:=hL.2.1 (by omega)
            have hR2:=hR.2.1 (by omega)
            change _ = word (2^4096) n2 _ at hL2
            change _ = word (2^4096) n2 _ at hR2
            rw [hL2,hR2,hd2,Words.split (2^4096) n2 n2,
              Nat.shiftLeft_eq,show 2048*n = 4096*n2 by omega,pow_mul,Nat.mul_comm _ ((2^4096)^n2)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only
            rw [show 2*(n2+j) = n+2*j by omega,show n+2*j+2 = n+(2*j+2) by omega]
          · set n4:=2^k
            have hd4:2^(k+3 - 2) = n4+n4:=by dsimp [n4]; rw [show k+3 - 2 = k+1 by omega,pow_succ']; ring
            have hn4eq:n = 4*n4:=by dsimp [n,n4]; rw [pow_succ',pow_succ']; ring
            have hL4:=hL.2.2 (by omega)
            have hR4:=hR.2.2 (by omega)
            change _ = word (2^4096) n4 _ at hL4
            change _ = word (2^4096) n4 _ at hR4
            rw [hL4,hR4,hd4,Words.split (2^4096) n4 n4,
              Nat.shiftLeft_eq,show 1024*n = 4096*n4 by omega,pow_mul,Nat.mul_comm _ ((2^4096)^n4)]
            refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
            apply sum_congr rfl; intro j _; dsimp only
            rw [show 4*(n4+j) = n+4*j by omega,show n+4*j+4 = n+(4*j+4) by omega]
noncomputable def zrt:∀ d (a:ℕ → ℕ),
    (∀ i < 3*2^d,a i < 2^32) →
    (∀ i j,i ≤ j → j ≤ 3*2^d → a i ≤ a j) →
    Fl d (a 0+1) (word (2^32) (3*2^d) a) (Z1 (a 0+1) (a (3*2^d) - a 0)) =
      word (2^4096) (2^d) (fun i =>JY (a (3*i)+1) (Z1 (a (3*i)+1) (a (3*i+3) - a (3*i)))):=by
  intro d
  induction d with
  | zero =>
    intro a _ _
    unfold Fl
    rw [show 3*2^0 = 3 by decide,show (2^0:ℕ) = 1 by decide]
    by_cases hz:Z1 (a 0+1) (a 3 - a 0) = 0
    · have hbt:Nat.beq (Z1 (a 0+1) (a 3 - a 0)) 0 = true:=by rw [hz]; rfl
      rw [hbt,if_pos rfl]; simp [word,hz,zon]
    · have hbf:Nat.beq (Z1 (a 0+1) (a 3 - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
      rw [hbf,if_neg Bool.false_ne_true]; simp [word]
  | succ d ih =>
    intro a ha hmon
    set n:=2^d
    have hn_pos:0 < n:=Nat.two_pow_pos d
    have hdim:3*2^(d+1) = 3*n+3*n:=by dsimp [n]; rw [pow_succ']; ring
    have hdim2:2^(d+1) = n+n:=by dsimp [n]; rw [pow_succ']; ring
    have h0m:=hmon 0 (3*n) (Nat.zero_le _) (by rw [hdim]; omega)
    have hm2:=hmon (3*n) (3*n+3*n) (by omega) (le_of_eq hdim.symm)
    have hlen:a (3*n+3*n) - a 0 = (a (3*n) - a 0)+(a (3*n+3*n) - a (3*n)):=by omega
    have hss:=za6 (a 0+1) (a (3*n) - a 0) (a (3*n+3*n) - a (3*n))
    rw [show a 0+1+(a (3*n) - a 0) = a (3*n)+1 by omega] at hss
    have hsp:=Fp (nL:=3*n) (nR:=3*n) a (by rwa [← hdim])
    have hL:=ih a (fun i hi =>ha i (by rw [hdim]; omega)) (fun i j h1 h2 =>hmon i j h1 (by rw [hdim]; omega))
    have hR:=ih (fun i =>a (3*n+i)) (fun i hi =>ha (3*n+i) (by rw [hdim]; omega)) (fun i j h1 h2 =>hmon (3*n+i) (3*n+j) (by omega) (by rw [hdim]; omega))
    simp only [Nat.add_zero] at hR
    unfold Fl
    by_cases hz:Z1 (a 0+1) (a (3*2^(d+1)) - a 0) = 0
    · have hbt:Nat.beq (Z1 (a 0+1) (a (3*2^(d+1)) - a 0)) 0 = true:=by rw [hz]; rfl
      rw [hbt,if_pos rfl]
      rw [hdim,hlen] at hz
      have hzL:Z1 (a 0+1) (a (3*n) - a 0) = 0:=by rw [← hss.1,hz,Nat.zero_mod]
      have hzR:Z1 (a (3*n)+1) (a (3*n+3*n) - a (3*n)) = 0:=by rw [← hss.2,hz,Nat.zero_shiftRight]
      have hp0 (s0 e0:ℕ):Fl d s0 e0 0 = 0:=by cases d <;> rfl
      rw [hzL,hp0] at hL; rw [hzR,hp0] at hR
      rw [hdim2,Words.split (2^4096) n n,← hL]
      have hr:word (2^4096) n (fun j =>JY (a (3*(n+j))+1) (Z1 (a (3*(n+j))+1) (a (3*(n+j)+3) - a (3*(n+j))))) = 0:=by
        calc word (2^4096) n (fun j =>JY (a (3*(n+j))+1) (Z1 (a (3*(n+j))+1) (a (3*(n+j)+3) - a (3*(n+j)))))
          _ = word (2^4096) n (fun i =>JY (a (3*n+3*i)+1) (Z1 (a (3*n+3*i)+1) (a (3*n+(3*i+3)) - a (3*n+3*i)))):=by
              apply sum_congr rfl; intro j _; dsimp only
              rw [show 3*(n+j) = 3*n+3*j by ring,show 3*n+3*j+3 = 3*n+(3*j+3) by ring]
          _ = 0:=hR.symm
      rw [hr,Nat.mul_zero,Nat.add_zero]
    · have hbf:Nat.beq (Z1 (a 0+1) (a (3*2^(d+1)) - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
      rw [hbf,if_neg Bool.false_ne_true]
      simp only [VN,FP,IH]
      simp only [Zg,ZN,Zh,ZP,Qv,Nat.one_shiftLeft]
      have hn_def:2^d = n:=rfl
      rw [hdim,hn_def,show 96*n = 32*(3*n) by ring,hsp.1,hsp.2,
        FH _ (fun i hi =>ha (3*n+i) (by rw [hdim]; omega)) (by omega)]
      simp only [Nat.add_zero]
      rw [show 8*(a (3*n)+1 - (a 0+1)) = 8*(a (3*n) - a 0) by omega,
        hlen,hss.1,hss.2,hL,hR,hdim2,Words.split (2^4096) n n,
        Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^4096)^n)]
      refine congrArg (fun z =>_+(2^4096)^n*z) ?_
      apply sum_congr rfl; intro j _; dsimp only
      rw [show 3*(n+j) = 3*n+3*j by ring,show 3*n+3*j+3 = 3*n+(3*j+3) by ring]
noncomputable def zfA:{v:ℕ // v = Nat.sub (Nat.shiftLeft 1 3072) 1}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zdO:{v:ℕ // v = Nat.sub (Nat.shiftLeft 1 1024) 1}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zqK (v:ℕ):Nat.land v zfA.val = v % 2^3072:=by
  rw [zfA.property]; exact IH v 3072
noncomputable def zi2 (v:ℕ):Nat.land v zdO.val = v % 2^1024:=by
  rw [zdO.property]; exact IH v 1024
noncomputable def zi1 (pA pB pC:ℕ × ℕ × ℕ) (w3:ℕ):ℕ × ℕ × ℕ × ℕ :=
  match pA with
  | (w1A,w2A,w4A) =>
    match pB with
    | (w1B,w2B,w4B) =>
      match pC with
      | (w1C,w2C,w4C) =>
        (Nat.add w1A (Nat.shiftLeft (Nat.add w1B (Nat.shiftLeft w1C 131072)) 131072),
         Nat.add w2A (Nat.shiftLeft (Nat.add w2B (Nat.shiftLeft w2C 65536)) 65536),
         w3,
         Nat.add w4A (Nat.shiftLeft (Nat.add w4B (Nat.shiftLeft w4C 32768)) 32768))
noncomputable def zqJ (pA pB pC:ℕ × ℕ × ℕ) (w3:ℕ) :
    let res:=zi1 pA pB pC w3
    res.1 = pA.1+(pB.1+pC.1 <<< 131072) <<< 131072 ∧
    res.2.1 = pA.2.1+(pB.2.1+pC.2.1 <<< 65536) <<< 65536 ∧
    res.2.2.1 = w3 ∧
    res.2.2.2 = pA.2.2+(pB.2.2+pC.2.2 <<< 32768) <<< 32768:=by
  rcases pA with ⟨a1,a2,a4⟩
  rcases pB with ⟨b1,b2,b4⟩
  rcases pC with ⟨c1,c2,c4⟩
  exact ⟨rfl,rfl,rfl,rfl⟩
noncomputable def zfJ (blk:ℕ):ℕ × ℕ × ℕ × ℕ :=
  if Nat.ble 7709 blk then (0,0,0,0) else
  Qn (Nat.shiftRight zcP.val (Nat.mul 3072 blk)) fun eSh =>
  Qn (Nat.land eSh zfA.val) fun e96 =>
  Qn (Nat.land e96 4294967295) fun e0 =>
  Qn (Nat.land (Nat.shiftRight eSh 3072) 4294967295) fun eEnd =>
  Qn (Nat.add e0 1) fun s0 =>
  Qn (WheelSheets.segment s0 (Nat.sub eEnd e0)) fun z =>
  if Nat.beq z 0 then (0,0,0,0) else
  Qn (Fl 5 s0 e96 z) fun w3 =>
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
  zi1 (JU 5 s0 eA zA) (JU 5 sB eB zB) (JU 5 sC eC zC) w3
noncomputable def Qc (i:ℕ):ℕ :=
  if i < zw then Vk (eRaw (origin+i)+1) (Z1 (eRaw (origin+i)+1) (eRaw (origin+i+1) - eRaw (origin+i))) else 0
noncomputable def QR (i:ℕ):ℕ :=
  if i < zw/2 then Jj (eRaw (origin+2*i)+1) (Z1 (eRaw (origin+2*i)+1) (eRaw (origin+2*i+2) - eRaw (origin+2*i))) else 0
noncomputable def Vp (i:ℕ):ℕ :=
  if i < zw/3 then JY (eRaw (origin+3*i)+1) (Z1 (eRaw (origin+3*i)+1) (eRaw (origin+3*i+3) - eRaw (origin+3*i))) else 0
noncomputable def Vq (i:ℕ):ℕ :=
  if i < zw/4 then J8 (eRaw (origin+4*i)+1) (Z1 (eRaw (origin+4*i)+1) (eRaw (origin+4*i+4) - eRaw (origin+4*i))) else 0
noncomputable def zmt (i:ℕ):Qc i < 2^4096:=by unfold Qc; split_ifs; exact zn3 _ _; exact Nat.two_pow_pos _
noncomputable def zmu (i:ℕ):QR i < 2^4096:=by unfold QR; split_ifs; exact zob _ _; exact Nat.two_pow_pos _
noncomputable def zmv (i:ℕ):Vp i < 2^4096:=by unfold Vp; split_ifs; exact zom _ _; exact Nat.two_pow_pos _
noncomputable def zmw (i:ℕ):Vq i < 2^4096:=by unfold Vq; split_ifs; exact zot _ _; exact Nat.two_pow_pos _
noncomputable def zrq (blk:ℕ) :
    let res:=zfJ blk
    res.1 = word (2^4096) 96 (fun i =>Qc (96*blk+i)) ∧
    res.2.1 = word (2^4096) 48 (fun i =>QR (48*blk+i)) ∧
    res.2.2.1 = word (2^4096) 32 (fun i =>Vp (32*blk+i)) ∧
    res.2.2.2 = word (2^4096) 24 (fun i =>Vq (24*blk+i)):=by
  intro res; dsimp only [res]; unfold zfJ
  by_cases hge:7709 ≤ blk
  · rw [if_pos (Nat.ble_eq.mpr hge)]
    refine ⟨?_,?_,?_,?_⟩
    all_goals (symm; apply sum_eq_zero; intro i _; dsimp only [Qc,QR,Vp,Vq,zw]; rw [if_neg (by omega),Nat.zero_mul])
  · have hbf:Nat.ble 7709 blk = false:=Bool.eq_false_iff.mpr (fun h =>hge (Nat.le_of_ble_eq_true h))
    rw [hbf,if_neg Bool.false_ne_true]
    let a:ℕ → ℕ:=fun r =>eRaw (origin+96*blk+r)
    have hE:=zl0
    have hsh:zcP.val >>> (3072*blk) = word (2^32) (740065 - 96*blk) (fun r =>a r):=by
      rw [hE,show 3072*blk = 32*(96*blk) by ring]
      have hdim:740065 = 96*blk+(740065 - 96*blk):=by omega
      have hsp:=(Fp (nL:=96*blk) (nR:=740065 - 96*blk) (fun r =>eRaw (origin+r)) (fun r _ =>zaF _)).2
      rw [← hdim] at hsp; rw [hsp]; apply sum_congr rfl; intro r _; dsimp only [a]; rw [Nat.add_assoc]
    have hrem_ge:97 ≤ 740065 - 96*blk:=by omega
    have hfit_a:∀ r < 97,a r < 2^32:=fun r _ =>zaF _
    have he96:(word (2^32) (740065 - 96*blk) (fun r =>a r)) % 2^3072 = word (2^32) 96 a:=by
      rw [show (3072:ℕ) = 32*96 by decide]
      have hdim:740065 - 96*blk = 96+(740065 - 96*blk - 96):=by omega
      have hsp:=(Fp (nL:=96) (nR:=740065 - 96*blk - 96) a (fun r _ =>zaF _)).1
      rwa [← hdim] at hsp
    have he0:word (2^32) 96 a % 2^32 = a 0:=FH a (fun r hr =>hfit_a r (by omega)) (by decide)
    have heEnd:(word (2^32) (740065 - 96*blk) (fun r =>a r) >>> 3072) % 2^32 = a 96:=by
      rw [show (3072:ℕ) = 32*96 by decide]
      have hdim:740065 - 96*blk = 96+(740065 - 96*blk - 96):=by omega
      have hsp:=(Fp (nL:=96) (nR:=740065 - 96*blk - 96) a (fun r _ =>zaF _)).2
      rw [← hdim] at hsp; rw [hsp,FH _ (fun r _ =>zaF _) (by omega),Nat.add_zero]
    rw [Qv,Zh,hsh,VN]
    rw [zqK,he96,VN]
    rw [FP,he0,VN]
    rw [FP,Qv,heEnd,VN]
    rw [Zg,VN]
    rw [ZN,WheelSheets.segment_eq,VN]
    have hmon:∀ i j,i ≤ j → j ≤ 96 → a i ≤ a j:=fun i j h1 h2 =>
      zez (by omega) (by dsimp only [origin]; omega)
    have ze0:=Fp (nL:=32) (nR:=64) a (fun r hr =>hfit_a r (by omega))
    have zdw:=Fp (nL:=32) (nR:=32) (fun r =>a (32+r)) (fun r hr =>hfit_a (32+r) (by omega))
    have ha032:=hmon 0 32 (by decide) (by decide)
    have ha3264:=hmon 32 64 (by decide) (by decide)
    have ha6496:=hmon 64 96 (by decide) (by decide)
    have hlen1:a 96 - a 0 = (a 32 - a 0)+(a 96 - a 32):=by omega
    have hlen2:a 96 - a 32 = (a 64 - a 32)+(a 96 - a 64):=by omega
    have hss1:=za6 (a 0+1) (a 32 - a 0) (a 96 - a 32)
    rw [show a 0+1+(a 32 - a 0) = a 32+1 by omega] at hss1
    have hss2:=za6 (a 32+1) (a 64 - a 32) (a 96 - a 64)
    rw [show a 32+1+(a 64 - a 32) = a 64+1 by omega] at hss2
    have h3:=zrt 5 a (fun r hr =>hfit_a r (by omega)) (fun i j h1 h2 =>hmon i j h1 (by omega))
    have hA:=zfI 5 a (fun r hr =>hfit_a r (by omega)) (fun i j h1 h2 =>hmon i j h1 (by omega))
    have hB:=zfI 5 (fun r =>a (32+r)) (fun r hr =>hfit_a (32+r) (by omega)) (fun i j h1 h2 =>hmon (32+i) (32+j) (by omega) (by omega))
    have hC:=zfI 5 (fun r =>a (64+r)) (fun r hr =>hfit_a (64+r) (by omega)) (fun i j h1 h2 =>hmon (64+i) (64+j) (by omega) (by omega))
    rw [show 3*2^5 = 96 by decide,show (2^5:ℕ) = 32 by decide] at h3
    rw [show (2^5:ℕ) = 32 by decide,show 5 - 1 = 4 by decide,show 5 - 2 = 3 by decide,
      show (2^4:ℕ) = 16 by decide,show (2^3:ℕ) = 8 by decide] at hA hB hC
    rw [Nat.add_zero,show 32+32 = 64 by decide] at hB
    rw [Nat.add_zero,show 64+32 = 96 by decide] at hC
    by_cases hz:Z1 (a 0+1) (a 96 - a 0) = 0
    · have hbt:Nat.beq (Z1 (a 0+1) (a 96 - a 0)) 0 = true:=by rw [hz]; rfl
      rw [hbt,if_pos rfl]
      have hzA:Z1 (a 0+1) (a 32 - a 0) = 0:=by rw [← hss1.1,← hlen1,hz,Nat.zero_mod]
      have hzBC:Z1 (a 32+1) (a 96 - a 32) = 0:=by rw [← hss1.2,← hlen1,hz,Nat.zero_shiftRight]
      have hzB:Z1 (a 32+1) (a 64 - a 32) = 0:=by rw [← hss2.1,← hlen2,hzBC,Nat.zero_mod]
      have hzC:Z1 (a 64+1) (a 96 - a 64) = 0:=by rw [← hss2.2,← hlen2,hzBC,Nat.zero_shiftRight]
      rw [hz,show Fl 5 (a 0+1) (word (2^32) 96 a) 0 = 0 from rfl] at h3
      rw [hzA,show JU 5 (a 0+1) (word (2^32) 32 a) 0 = (0,0,0) from rfl] at hA
      rw [hzB,show JU 5 (a 32+1) (word (2^32) 32 (fun r =>a (32+r))) 0 = (0,0,0) from rfl] at hB
      rw [hzC,show JU 5 (a 64+1) (word (2^32) 32 (fun r =>a (64+r))) 0 = (0,0,0) from rfl] at hC
      refine ⟨?_,?_,?_,?_⟩
      · have hw1:word (2^4096) 96 (fun i =>Qc (96*blk+i)) =
            word (2^4096) 32 (fun i =>Vk (a i+1) (Z1 (a i+1) (a (i+1) - a i))) +
            (2^4096)^32*(word (2^4096) 32 (fun i =>Vk (a (32+i)+1) (Z1 (a (32+i)+1) (a (32+(i+1)) - a (32+i)))) +
            (2^4096)^32*word (2^4096) 32 (fun i =>Vk (a (64+i)+1) (Z1 (a (64+i)+1) (a (64+(i+1)) - a (64+i))))):=by
          rw [show (96:ℕ) = 32+64 by decide,Words.split (2^4096) 32 64,
            show (64:ℕ) = 32+32 by decide,Words.split (2^4096) 32 32]
          refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^32 * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^32 * ·) ?_)))
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Qc,a,zw]; rw [if_pos (by omega),show origin+(96*blk+i) = origin+96*blk+i by omega,show origin+96*blk+i+1 = origin+96*blk+(i+1) by omega]
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Qc,a,zw]; rw [if_pos (by omega),show origin+(96*blk+(32+i)) = origin+96*blk+(32+i) by omega,show origin+96*blk+(32+i)+1 = origin+96*blk+(32+(i+1)) by omega]
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Qc,a,zw]; rw [if_pos (by omega),show origin+(96*blk+(32+(32+i))) = origin+96*blk+(64+i) by omega,show origin+96*blk+(64+i)+1 = origin+96*blk+(64+(i+1)) by omega]
        rw [hw1,← hA.1,← hB.1,← hC.1]; simp
      · have hw2:word (2^4096) 48 (fun i =>QR (48*blk+i)) =
            word (2^4096) 16 (fun i =>Jj (a (2*i)+1) (Z1 (a (2*i)+1) (a (2*i+2) - a (2*i)))) +
            (2^4096)^16*(word (2^4096) 16 (fun i =>Jj (a (32+2*i)+1) (Z1 (a (32+2*i)+1) (a (32+(2*i+2)) - a (32+2*i)))) +
            (2^4096)^16*word (2^4096) 16 (fun i =>Jj (a (64+2*i)+1) (Z1 (a (64+2*i)+1) (a (64+(2*i+2)) - a (64+2*i))))):=by
          rw [show (48:ℕ) = 16+32 by decide,Words.split (2^4096) 16 32,
            show (32:ℕ) = 16+16 by decide,Words.split (2^4096) 16 16]
          refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^16 * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^16 * ·) ?_)))
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [QR,a,zw]; rw [if_pos (by omega),show origin+2*(48*blk+i) = origin+96*blk+2*i by omega,show origin+96*blk+2*i+2 = origin+96*blk+(2*i+2) by omega]
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [QR,a,zw]; rw [if_pos (by omega),show origin+2*(48*blk+(16+i)) = origin+96*blk+(32+2*i) by omega,show origin+96*blk+(32+2*i)+2 = origin+96*blk+(32+(2*i+2)) by omega]
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [QR,a,zw]; rw [if_pos (by omega),show origin+2*(48*blk+(16+(16+i))) = origin+96*blk+(64+2*i) by omega,show origin+96*blk+(64+2*i)+2 = origin+96*blk+(64+(2*i+2)) by omega]
        rw [hw2,← hA.2.1 (by decide),← hB.2.1 (by decide),← hC.2.1 (by decide)]; simp
      · dsimp only; rw [h3]; apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vp,a,zw]
        rw [if_pos (by omega),show origin+3*(32*blk+i) = origin+96*blk+3*i by omega,show origin+96*blk+3*i+3 = origin+96*blk+(3*i+3) by omega]
      · have hw4:word (2^4096) 24 (fun i =>Vq (24*blk+i)) =
            word (2^4096) 8 (fun i =>J8 (a (4*i)+1) (Z1 (a (4*i)+1) (a (4*i+4) - a (4*i)))) +
            (2^4096)^8*(word (2^4096) 8 (fun i =>J8 (a (32+4*i)+1) (Z1 (a (32+4*i)+1) (a (32+(4*i+4)) - a (32+4*i)))) +
            (2^4096)^8*word (2^4096) 8 (fun i =>J8 (a (64+4*i)+1) (Z1 (a (64+4*i)+1) (a (64+(4*i+4)) - a (64+4*i))))):=by
          rw [show (24:ℕ) = 8+16 by decide,Words.split (2^4096) 8 16,
            show (16:ℕ) = 8+8 by decide,Words.split (2^4096) 8 8]
          refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^8 * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^8 * ·) ?_)))
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vq,a,zw]; rw [if_pos (by omega),show origin+4*(24*blk+i) = origin+96*blk+4*i by omega,show origin+96*blk+4*i+4 = origin+96*blk+(4*i+4) by omega]
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vq,a,zw]; rw [if_pos (by omega),show origin+4*(24*blk+(8+i)) = origin+96*blk+(32+4*i) by omega,show origin+96*blk+(32+4*i)+4 = origin+96*blk+(32+(4*i+4)) by omega]
          · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vq,a,zw]; rw [if_pos (by omega),show origin+4*(24*blk+(8+(8+i))) = origin+96*blk+(64+4*i) by omega,show origin+96*blk+(64+4*i)+4 = origin+96*blk+(64+(4*i+4)) by omega]
        rw [hw4,← hA.2.2 (by decide),← hB.2.2 (by decide),← hC.2.2 (by decide)]; simp
    · have hbf2:Nat.beq (Z1 (a 0+1) (a 96 - a 0)) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hz (Nat.eq_of_beq_eq_true h))
      rw [hbf2,if_neg Bool.false_ne_true]
      rw [show (32+64:ℕ) = 96 by decide,show 32*32 = 1024 by decide] at ze0
      rw [show (32+32:ℕ) = 64 by decide,show 32*32 = 1024 by decide] at zdw
      have zo6:(fun j =>a (32+(32+j))) = (fun r =>a (64+r)):=funext fun j =>by rw [← Nat.add_assoc]
      rw [zo6] at zdw
      rw [VN]
      rw [zi2,ze0.1,VN]
      rw [Qv,ze0.2,VN]
      rw [zi2,zdw.1,VN]
      rw [Qv,zdw.2,VN]
      rw [FP,Zg,FH _ (fun r hr =>hfit_a (32+r) (by omega)) (by decide),Nat.add_zero,VN]
      rw [FP,Zg,FH _ (fun r hr =>hfit_a (64+r) (by omega)) (by decide),Nat.add_zero,VN]
      rw [Zh,ZN,show 8*(a 32+1 - (a 0+1)) = 8*(a 32 - a 0) by omega,VN]
      rw [Zh,ZN,show 8*(a 64+1 - (a 32+1)) = 8*(a 64 - a 32) by omega,VN]
      rw [IH,hlen1,hss1.1,VN]
      rw [Qv,hss1.2,VN]
      rw [IH,hlen2,hss2.1,VN]
      rw [Qv,hss2.2,VN]
      have hjp:=zqJ (JU 5 (a 0+1) (word (2^32) 32 a) (Z1 (a 0+1) (a 32 - a 0)))
        (JU 5 (a 32+1) (word (2^32) 32 fun r =>a (32+r)) (Z1 (a 32+1) (a 64 - a 32)))
        (JU 5 (a 64+1) (word (2^32) 32 fun r =>a (64+r)) (Z1 (a 64+1) (a 96 - a 64)))
        (Fl 5 (a 0+1) (word (2^32) 96 a) (Z1 (a 0+1) (a 32 - a 0+(a 64 - a 32+(a 96 - a 64)))))
      have hsh_gen:∀ w n x:ℕ,x <<< (w*n) = (2^w)^n*x:=fun w n x =>by
        rw [Nat.shiftLeft_eq,← pow_mul,Nat.mul_comm]
      have hsh1:∀ x:ℕ,x <<< 131072 = (2^4096)^32*x:=fun x =>
        (congrArg (x <<< ·) (by decide:131072 = 4096*32)).trans (hsh_gen 4096 32 x)
      have hsh2:∀ x:ℕ,x <<< 65536 = (2^4096)^16*x:=fun x =>
        (congrArg (x <<< ·) (by decide:65536 = 4096*16)).trans (hsh_gen 4096 16 x)
      have hsh4:∀ x:ℕ,x <<< 32768 = (2^4096)^8*x:=fun x =>
        (congrArg (x <<< ·) (by decide:32768 = 4096*8)).trans (hsh_gen 4096 8 x)
      refine ⟨?_,?_,?_,?_⟩
      · rw [hjp.1]
        have hsp96:word (2^4096) 96 (fun i =>Qc (96*blk+i)) =
            word (2^4096) 32 (fun i =>Qc (96*blk+i)) +
            (2^4096)^32*(word (2^4096) 32 (fun i =>Qc (96*blk+(32+i))) +
            (2^4096)^32*word (2^4096) 32 (fun i =>Qc (96*blk+(32+(32+i))))):=by
          have s1:=Words.split (2^4096) 32 64 (fun i =>Qc (96*blk+i))
          have s2:=Words.split (2^4096) 32 32 (fun i =>Qc (96*blk+(32+i)))
          rw [show 32+64 = 96 by decide] at s1
          rw [show 32+32 = 64 by decide] at s2
          rw [s1,s2]
        rw [hA.1,hB.1,hC.1,hsh1,hsh1,hsp96]
        refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^32 * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^32 * ·) ?_)))
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Qc,a,zw]
          rw [if_pos (by omega),show origin+(96*blk+i) = origin+96*blk+i by omega,show origin+96*blk+i+1 = origin+96*blk+(i+1) by omega]
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Qc,a,zw]
          rw [if_pos (by omega),show origin+(96*blk+(32+i)) = origin+96*blk+(32+i) by omega,show origin+96*blk+(32+i)+1 = origin+96*blk+(32+(i+1)) by omega]
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Qc,a,zw]
          rw [if_pos (by omega),show origin+(96*blk+(32+(32+i))) = origin+96*blk+(64+i) by omega,show origin+96*blk+(64+i)+1 = origin+96*blk+(64+(i+1)) by omega]
      · rw [hjp.2.1]
        have hsp48:word (2^4096) 48 (fun i =>QR (48*blk+i)) =
            word (2^4096) 16 (fun i =>QR (48*blk+i)) +
            (2^4096)^16*(word (2^4096) 16 (fun i =>QR (48*blk+(16+i))) +
            (2^4096)^16*word (2^4096) 16 (fun i =>QR (48*blk+(16+(16+i))))):=by
          have s1:=Words.split (2^4096) 16 32 (fun i =>QR (48*blk+i))
          have s2:=Words.split (2^4096) 16 16 (fun i =>QR (48*blk+(16+i)))
          rw [show 16+32 = 48 by decide] at s1
          rw [show 16+16 = 32 by decide] at s2
          rw [s1,s2]
        rw [hA.2.1 (by decide),hB.2.1 (by decide),hC.2.1 (by decide),hsh2,hsh2,hsp48]
        refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^16 * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^16 * ·) ?_)))
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [QR,a,zw]
          rw [if_pos (by omega),show origin+2*(48*blk+i) = origin+96*blk+2*i by omega,show origin+96*blk+2*i+2 = origin+96*blk+(2*i+2) by omega]
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [QR,a,zw]
          rw [if_pos (by omega),show origin+2*(48*blk+(16+i)) = origin+96*blk+(32+2*i) by omega,show origin+96*blk+(32+2*i)+2 = origin+96*blk+(32+(2*i+2)) by omega]
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [QR,a,zw]
          rw [if_pos (by omega),show origin+2*(48*blk+(16+(16+i))) = origin+96*blk+(64+2*i) by omega,show origin+96*blk+(64+2*i)+2 = origin+96*blk+(64+(2*i+2)) by omega]
      · rw [hjp.2.2.1,← hlen2,← hlen1,h3]; apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vp,a,zw]
        rw [if_pos (by omega),show origin+3*(32*blk+i) = origin+96*blk+3*i by omega,show origin+96*blk+3*i+3 = origin+96*blk+(3*i+3) by omega]
      · rw [hjp.2.2.2]
        have hsp24:word (2^4096) 24 (fun i =>Vq (24*blk+i)) =
            word (2^4096) 8 (fun i =>Vq (24*blk+i)) +
            (2^4096)^8*(word (2^4096) 8 (fun i =>Vq (24*blk+(8+i))) +
            (2^4096)^8*word (2^4096) 8 (fun i =>Vq (24*blk+(8+(8+i))))):=by
          have s1:=Words.split (2^4096) 8 16 (fun i =>Vq (24*blk+i))
          have s2:=Words.split (2^4096) 8 8 (fun i =>Vq (24*blk+(8+i)))
          rw [show 8+16 = 24 by decide] at s1
          rw [show 8+8 = 16 by decide] at s2
          rw [s1,s2]
        rw [hA.2.2 (by decide),hB.2.2 (by decide),hC.2.2 (by decide),hsh4,hsh4,hsp24]
        refine congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^8 * ·) (congrArg₂ (· + ·) ?_ (congrArg ((2^4096)^8 * ·) ?_)))
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vq,a,zw]
          rw [if_pos (by omega),show origin+4*(24*blk+i) = origin+96*blk+4*i by omega,show origin+96*blk+4*i+4 = origin+96*blk+(4*i+4) by omega]
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vq,a,zw]
          rw [if_pos (by omega),show origin+4*(24*blk+(8+i)) = origin+96*blk+(32+4*i) by omega,show origin+96*blk+(32+4*i)+4 = origin+96*blk+(32+(4*i+4)) by omega]
        · apply sum_congr rfl; intro i hi; have:=mem_range.mp hi; dsimp only [Vq,a,zw]
          rw [if_pos (by omega),show origin+4*(24*blk+(8+(8+i))) = origin+96*blk+(64+4*i) by omega,show origin+96*blk+(64+4*i)+4 = origin+96*blk+(64+(4*i+4)) by omega]
noncomputable def PC:ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0,blk =>zfJ blk
  | d+1,blk =>
    Qn (Nat.shiftLeft 1 d) fun n =>
    match PC d blk with
    | (w1L,w2L,w3L,w4L) =>
      match PC d (Nat.add blk n) with
      | (w1R,w2R,w3R,w4R) =>
        (Nat.add w1L (Nat.shiftLeft w1R (Nat.mul 393216 n)),
         Nat.add w2L (Nat.shiftLeft w2R (Nat.mul 196608 n)),
         Nat.add w3L (Nat.shiftLeft w3R (Nat.mul 131072 n)),
         Nat.add w4L (Nat.shiftLeft w4R (Nat.mul 98304 n)))
noncomputable def zrr:∀ d blk,
    let res:=PC d blk
    res.1 = word (2^4096) (96*2^d) (fun i =>Qc (96*blk+i)) ∧
    res.2.1 = word (2^4096) (48*2^d) (fun i =>QR (48*blk+i)) ∧
    res.2.2.1 = word (2^4096) (32*2^d) (fun i =>Vp (32*blk+i)) ∧
    res.2.2.2 = word (2^4096) (24*2^d) (fun i =>Vq (24*blk+i)):=by
  intro d
  induction d with
  | zero =>intro blk; simpa only [PC,pow_zero,Nat.mul_one] using zrq blk
  | succ d ih =>
    intro blk; dsimp only; unfold PC; simp only [VN,Zg,Zh,ZP,Nat.one_shiftLeft]
    set n:=2^d
    have hL:=ih blk; have hR:=ih (blk+n)
    refine ⟨?_,?_,?_,?_⟩
    · rw [hL.1,hR.1,show 96*2^(d+1) = 96*n+96*n by dsimp [n]; rw [pow_succ']; ring,
        Words.split (2^4096) (96*n) (96*n),Nat.shiftLeft_eq,show 393216*n = 4096*(96*n) by ring,
        pow_mul,Nat.mul_comm _ ((2^4096)^(96*n))]
      refine congrArg (fun z =>_+(2^4096)^(96*n)*z) ?_
      apply sum_congr rfl; intro i _; dsimp only; rw [show 96*(blk+n)+i = 96*blk+(96*n+i) by ring]
    · rw [hL.2.1,hR.2.1,show 48*2^(d+1) = 48*n+48*n by dsimp [n]; rw [pow_succ']; ring,
        Words.split (2^4096) (48*n) (48*n),Nat.shiftLeft_eq,show 196608*n = 4096*(48*n) by ring,
        pow_mul,Nat.mul_comm _ ((2^4096)^(48*n))]
      refine congrArg (fun z =>_+(2^4096)^(48*n)*z) ?_
      apply sum_congr rfl; intro i _; dsimp only; rw [show 48*(blk+n)+i = 48*blk+(48*n+i) by ring]
    · rw [hL.2.2.1,hR.2.2.1,show 32*2^(d+1) = 32*n+32*n by dsimp [n]; rw [pow_succ']; ring,
        Words.split (2^4096) (32*n) (32*n),Nat.shiftLeft_eq,show 131072*n = 4096*(32*n) by ring,
        pow_mul,Nat.mul_comm _ ((2^4096)^(32*n))]
      refine congrArg (fun z =>_+(2^4096)^(32*n)*z) ?_
      apply sum_congr rfl; intro i _; dsimp only; rw [show 32*(blk+n)+i = 32*blk+(32*n+i) by ring]
    · rw [hL.2.2.2,hR.2.2.2,show 24*2^(d+1) = 24*n+24*n by dsimp [n]; rw [pow_succ']; ring,
        Words.split (2^4096) (24*n) (24*n),Nat.shiftLeft_eq,show 98304*n = 4096*(24*n) by ring,
        pow_mul,Nat.mul_comm _ ((2^4096)^(24*n))]
      refine congrArg (fun z =>_+(2^4096)^(24*n)*z) ?_
      apply sum_congr rfl; intro i _; dsimp only; rw [show 24*(blk+n)+i = 24*blk+(24*n+i) by ring]
inductive zk where
  | leaf (v:ℕ)
  | node (l r:zk)
noncomputable def VH:List Bool → zk → ℕ
  | [],.leaf v =>v
  | false :: rest,.node l _ =>VH rest l
  | true :: rest,.node _ r =>VH rest r
  | _,_ =>0
inductive Kf where
  | dead
  | liveLeaf
  | liveNode (l r:Kf)
noncomputable def ZO:Kf → List Bool → Bool
  | .dead,_ =>false
  | .liveLeaf,[] =>true
  | .liveNode l _,false :: rest =>ZO l rest
  | .liveNode _ r,true :: rest =>ZO r rest
  | _,_ =>false
noncomputable def Kf.isDead:Kf → Bool
  | .dead =>true
  | _ =>false
noncomputable def zdV (a b:ℕ):Nat.lor a b = a ||| b:=rfl
noncomputable def zdW (a b:ℕ):Nat.xor a b = a ^^^ b:=rfl
noncomputable def zgL:∀ (a b:ℕ),
    (∀ i,¬ (a.testBit i = true ∧ b.testBit i = true)) →
    ∀ i,(a+b).testBit i = (a.testBit i || b.testBit i):=by
  intro a b hdisj
  induction n:a+b using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    subst n
    intro i
    by_cases h0:a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl,rfl⟩; simp
    · have ha0:a % 2 = 0 ∨ a % 2 = 1:=Nat.mod_two_eq_zero_or_one a
      have hb0:b % 2 = 0 ∨ b % 2 = 1:=Nat.mod_two_eq_zero_or_one b
      have hnc:a % 2+b % 2 < 2:=by
        rcases ha0 with ha | ha <;> rcases hb0 with hb | hb
        · omega
        · omega
        · omega
        · exfalso; apply hdisj 0; simp [Nat.testBit_zero,ha,hb]
      have YW:(a+b)/2 = a/2+b/2:=by omega
      have Ye:(a+b) % 2 = a % 2+b % 2:=by omega
      cases i with
      | zero =>
        simp only [Nat.testBit_zero,Ye]
        rcases ha0 with ha | ha <;> rcases hb0 with hb | hb <;> simp [ha,hb] at hnc ⊢
      | succ k =>
        rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,YW]
        have hlt:a/2+b/2 < a+b:=by omega
        have hdisj':∀ j,¬ ((a/2).testBit j = true ∧ (b/2).testBit j = true):=fun j h =>
          hdisj (j+1) (by simpa only [Nat.testBit_succ] using h)
        exact ih (a/2+b/2) hlt (a/2) (b/2) hdisj' rfl k
noncomputable def zf4 {x p:ℕ} (hb:x.testBit p = true) :
    2^p ≤ x ∧ ∀ i,(x - 2^p).testBit i = if i = p then false else x.testBit i:=by
  have hge:2^p ≤ x:=by
    by_contra! hlt
    have:=Nat.testBit_lt_two_pow hlt
    rw [hb] at this; cases this
  refine ⟨hge,?_⟩
  have hsub_bit:(x - 2^p).testBit p = false:=by
    rw [Nat.testBit,Nat.shiftRight_eq_div_pow]
    have YW:(x - 2^p)/2^p = x/2^p - 1:=by
      have h1:=Nat.add_div_right (x - 2^p) (Nat.two_pow_pos p)
      rw [Nat.sub_add_cancel hge] at h1
      exact Nat.eq_sub_of_add_eq h1.symm
    rw [YW]
    rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod] at hb
    have hodd:(x/2^p) % 2 = 1:=by
      rcases Nat.mod_two_eq_zero_or_one (x/2^p) with h | h
      · rw [h] at hb; cases hb
      · exact h
    have hdm:=Nat.div_add_mod (x/2^p) 2
    have Qo:0 < x/2^p:=by omega
    rw [Nat.and_comm,Nat.and_one_is_mod,show (x/2^p - 1) % 2 = 0 by omega]; rfl
  have hdisj:∀ i,¬ ((x - 2^p).testBit i = true ∧ (2^p).testBit i = true):=by
    intro i ⟨h1,h2⟩
    rw [Nat.testBit_two_pow] at h2
    have hip:p = i:=of_decide_eq_true h2
    subst hip; rw [hsub_bit] at h1; cases h1
  have Po:=zgL (x - 2^p) (2^p) hdisj
  rw [Nat.sub_add_cancel hge] at Po
  intro i; specialize Po i; rw [Nat.testBit_two_pow] at Po
  by_cases hip:i = p
  · subst hip; rw [if_pos rfl,hsub_bit]
  · rw [decide_eq_false (Ne.symm hip),Bool.or_false] at Po
    rw [if_neg hip,Po]
noncomputable def zgl {x p:ℕ} (hb:x.testBit p = false) :
    ∀ i,(x+2^p).testBit i = if i = p then true else x.testBit i:=by
  have hdisj:∀ i,¬ (x.testBit i = true ∧ (2^p).testBit i = true):=by
    intro i ⟨h1,h2⟩
    rw [Nat.testBit_two_pow] at h2
    have hip:p = i:=of_decide_eq_true h2
    subst hip; rw [hb] at h1; cases h1
  have Po:=zgL x (2^p) hdisj
  intro i; rw [Po i,Nat.testBit_two_pow]
  by_cases hip:i = p
  · subst hip; rw [if_pos rfl,decide_eq_true rfl,Bool.or_true]
  · rw [if_neg hip,decide_eq_false (Ne.symm hip),Bool.or_false]
noncomputable def zgS:∀ {n:ℕ},n ≠ 0 → ∃ q,n.testBit q = true:=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · have hne:m/2 ≠ 0:=by omega
      obtain ⟨q,hq⟩:=ih (m/2) (by omega) hne
      exact ⟨q+1,by rwa [Nat.testBit_succ]⟩
    · exact ⟨0,by simp [Nat.testBit_zero,ho]⟩
noncomputable def JJ (i j idx:ℕ):ℕ :=
  if idx.testBit i = idx.testBit j then idx
  else if idx.testBit i then idx+(2^j - 2^i)
  else idx - (2^j - 2^i)
noncomputable def zbd {i j idx:ℕ} (hij:i < j) :
    ∀ p,(JJ i j idx).testBit p =
      if p = i then idx.testBit j else if p = j then idx.testBit i else idx.testBit p:=by
  have hne:i ≠ j:=by omega
  have hle_pow:2^i ≤ 2^j:=Nat.pow_le_pow_right (by decide) hij.le
  have VD:(2^j - 2^i)+2^i = 2^j:=Nat.sub_add_cancel hle_pow
  unfold JJ
  cases hb0:idx.testBit i <;> cases hb1:idx.testBit j
  · simp only [↓reduceIte]
    intro p; split_ifs with h1 h2
    · subst h1; exact hb0
    · subst h2; exact hb1
    · rfl
  · simp only [Bool.false_eq_true,↓reduceIte]
    have Qm:=zf4 hb1
    have hsub_i:(idx - 2^j).testBit i = false:=by rw [Qm.2 i,if_neg hne,hb0]
    set D:=2^j - 2^i
    have hge1:D+2^i ≤ idx:=VD ▸ Qm.1
    have hle2:2^i ≤ idx - D:=Nat.le_sub_of_add_le' hge1
    have heq:idx - D = (idx - 2^j)+2^i:=by
      rw [← VD,← Nat.sub_sub,Nat.sub_add_cancel hle2]
    rw [heq]
    intro p; rw [zgl hsub_i p,Qm.2 p]
  · simp only [Bool.true_eq_false,↓reduceIte]
    have Qm:=zf4 hb0
    have hsub_j:(idx - 2^i).testBit j = false:=by rw [Qm.2 j,if_neg (Ne.symm hne),hb1]
    have hge1:=Qm.1
    set D:=2^j - 2^i
    have heq:idx+D = (idx - 2^i)+(D+2^i):=by omega
    rw [heq,VD]
    intro p; rw [zgl hsub_j p,Qm.2 p]
    by_cases h1:p = i
    · subst h1; simp [hne]
    · by_cases h2:p = j
      · subst h2; simp [Ne.symm hne]
      · simp [h1,h2]
  · simp only [↓reduceIte]
    intro p; split_ifs with h1 h2
    · subst h1; exact hb0
    · subst h2; exact hb1
    · rfl
noncomputable def zf7 {N i j idx:ℕ} (hij:i < j) (hjN:j < N) (zE:idx < 2^N) :
    JJ i j idx < 2^N:=by
  by_contra! hge
  have hbit:∃ p ≥ N,(JJ i j idx).testBit p = true:=by
    have Qo:0 < JJ i j idx/2^N:=Nat.div_pos hge (Nat.two_pow_pos _)
    obtain ⟨q,hq⟩:=zgS (show JJ i j idx/2^N ≠ 0 by omega)
    refine ⟨N+q,by omega,?_⟩
    rwa [Nat.testBit,Nat.shiftRight_eq_div_pow,pow_add,← Nat.div_div_eq_div_mul,← Nat.shiftRight_eq_div_pow,← Nat.testBit]
  obtain ⟨p,hp,htb⟩:=hbit
  rw [zbd hij p,if_neg (by omega),if_neg (by omega)] at htb
  have hlt:=Nat.testBit_lt_two_pow (zE.trans_le (Nat.pow_le_pow_right (by decide) hp))
  rw [hlt] at htb; cases htb
noncomputable def KG (N i j:ℕ):ℕ × ℕ :=
  let δ:=Nat.mul 8 (Nat.sub (Nat.shiftLeft 1 j) (Nat.shiftLeft 1 i))
  let cMask:=Nat.shiftLeft (Yj (Nat.sub (Nat.sub N 1) i) (Nat.shiftLeft 16 i) (Nat.shiftLeft 8 i)) (Nat.shiftLeft 8 i)
  let rMask:=Yj (Nat.sub (Nat.sub N 1) j) (Nat.shiftLeft 16 j) (Nat.shiftLeft 8 j)
  (δ,Nat.land rMask cMask)
noncomputable def Fn (st:ℕ × ℕ) (x:ℕ):ℕ :=
  match st with
  | (δ,m01) =>
    zb x fun x =>
    if Nat.beq x 0 then 0 else
    zb (Nat.land (Nat.xor x (Nat.shiftRight x δ)) m01) fun t =>
    Nat.xor x (Nat.lor t (Nat.shiftLeft t δ))
noncomputable def Vy:List (ℕ × ℕ) → ℕ → ℕ
  | [],x =>x
  | st :: rest,x =>Vy rest (Fn st x)
noncomputable def zle (d h t:ℕ) (hh:0 < h) :
    (Yj d (2*h) h).testBit t = decide (t/h < 2^(d+1) ∧ (t/h) % 2 = 0):=by
  rw [Kz,QI (by omega) _ (fun _ _ =>Nat.sub_lt (Nat.two_pow_pos h) (by decide) |>.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Nat.testBit_two_pow_sub_one]
  have hd:t/(2*h) = (t/h)/2:=by rw [Nat.mul_comm,← Nat.div_div_eq_div_mul]
  have Ye:t % (2*h) < h ↔ (t/h) % 2 = 0:=by
    have h1:=Nat.div_add_mod t h
    have h2:=Nat.div_add_mod (t/h) 2
    have h3:t = 2*h*((t/h)/2)+(h*((t/h) % 2)+t % h):=by nlinarith
    have hlt1:t % h < h:=Nat.mod_lt t hh
    have hlt2:h*((t/h) % 2)+t % h < 2*h:=by
      rcases Nat.mod_two_eq_zero_or_one (t/h) with he | ho
      · rw [he]; omega
      · rw [ho]; omega
    have hmt:t % (2*h) = h*((t/h) % 2)+t % h:=by
      conv_lhs =>rw [h3]
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hlt2]
    rw [hmt]
    rcases Nat.mod_two_eq_zero_or_one (t/h) with he | ho
    · rw [he,Nat.mul_zero,Nat.zero_add]; simp [hlt1]
    · rw [ho,Nat.mul_one]; simp [show ¬ h+t % h < h by omega]
  have hlt_iff:(t/h)/2 < 2^d ↔ t/h < 2^(d+1):=by
    rw [pow_succ',Nat.div_lt_iff_lt_mul (by decide),Nat.mul_comm]
  have hd1:decide ((t/h)/2 < 2^d) = decide (t/h < 2^(d+1)):=decide_eq_decide.mpr hlt_iff
  have hd2:decide (t % (2*h) < h) = decide ((t/h) % 2 = 0):=decide_eq_decide.mpr Ye
  rw [hd,hd1,hd2]
  by_cases h1:t/h < 2^(d+1) <;> by_cases h2:(t/h) % 2 = 0 <;> simp [h1,h2]
noncomputable def zf8 (n j:ℕ) :
    n.testBit j = decide ((n/2^j) % 2 = 1):=by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n/2^j) with h | h <;> simp [h]
noncomputable def zrc {N i j:ℕ} (hij:i < j) (hjN:j < N) :
    let st:=KG N i j
    st.1 = 8*(2^j - 2^i) ∧
    (∀ t,st.2.testBit t = decide (t/8 < 2^N ∧ (t/8).testBit j = false ∧ (t/8).testBit i = true)):=by
  dsimp only [KG]
  simp only [ZN,Zh,ZP,Qy,Nat.one_shiftLeft]
  have h8i:8 <<< i = 8*2^i:=Nat.shiftLeft_eq _ _
  have h16i:16 <<< i = 2*(8*2^i):=by rw [Nat.shiftLeft_eq]; ring
  have h8j:8 <<< j = 8*2^j:=Nat.shiftLeft_eq _ _
  have h16j:16 <<< j = 2*(8*2^j):=by rw [Nat.shiftLeft_eq]; ring
  have hpos8i:0 < 8*2^i:=by positivity
  have hpos8j:0 < 8*2^j:=by positivity
  have hc_bit:∀ t,((Yj (N - 1 - i) (16 <<< i) (8 <<< i)) <<< (8 <<< i)).testBit t =
      decide (t/8 < 2^N ∧ (t/8).testBit i = true):=by
    intro t
    rw [h8i,h16i,Nat.testBit_shiftLeft,zle _ _ _ hpos8i]
    have VD:2^(N - 1 - i+1) = 2^(N - i):=by congr 1; omega
    rw [VD]
    have hdiv_eq:t/(8*2^i) = (t/8)/2^i:=by rw [← Nat.div_div_eq_div_mul]
    by_cases hge:8*2^i ≤ t
    · have hsub_div:(t - 8*2^i)/(8*2^i) = (t/8)/2^i - 1:=by
        have h1:=Nat.add_div_right (t - 8*2^i) hpos8i
        rw [Nat.sub_add_cancel hge,hdiv_eq] at h1
        exact Nat.eq_sub_of_add_eq h1.symm
      have hpos_q:0 < (t/8)/2^i:=by
        rw [← hdiv_eq]; exact Nat.div_pos hge hpos8i
      rw [decide_eq_true hge,Bool.true_and,hsub_div,zf8]
      have hlt_iff:(t/8)/2^i - 1 < 2^(N - i) ∧ ((t/8)/2^i - 1) % 2 = 0 ↔
          t/8 < 2^N ∧ decide (((t/8)/2^i) % 2 = 1) = true:=by
        rw [decide_eq_true_eq]
        have hltN:(t/8)/2^i < 2^(N - i) ↔ t/8 < 2^N:=by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i),← pow_add,show N - i+i = N by omega]
        have heven:2^(N - i) = 2*2^(N - i - 1):=by
          rw [← pow_succ',show N - i - 1+1 = N - i by omega]
        have hdm:=Nat.div_add_mod ((t/8)/2^i) 2
        rcases Nat.mod_two_eq_zero_or_one ((t/8)/2^i) with h | h <;> omega
      exact decide_eq_decide.mpr hlt_iff
    · rw [decide_eq_false hge,Bool.false_and]
      have hq0:(t/8)/2^i = 0:=by rw [← hdiv_eq]; exact Nat.div_eq_of_lt (by omega)
      rw [zf8,hq0]; simp
  have hr_bit:∀ t,(Yj (N - 1 - j) (16 <<< j) (8 <<< j)).testBit t =
      decide (t/8 < 2^N ∧ (t/8).testBit j = false):=by
    intro t
    rw [h8j,h16j,zle _ _ _ hpos8j,zf8]
    have VD:2^(N - 1 - j+1) = 2^(N - j):=by congr 1; omega
    have hdiv_eq:t/(8*2^j) = (t/8)/2^j:=by rw [← Nat.div_div_eq_div_mul]
    rw [VD,hdiv_eq]
    have hltN:(t/8)/2^j < 2^(N - j) ↔ t/8 < 2^N:=by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show N - j+j = N by omega]
    have hmod0:((t/8)/2^j) % 2 = 0 ↔ decide (((t/8)/2^j) % 2 = 1) = false:=by
      rcases Nat.mod_two_eq_zero_or_one ((t/8)/2^j) with h | h <;> simp [h]
    exact decide_eq_decide.mpr (and_congr hltN hmod0)
  refine ⟨trivial,fun t =>?_⟩
  rw [Nat.testBit_and,hr_bit,hc_bit]
  by_cases h1:t/8 < 2^N <;> cases h2:(t/8).testBit j <;> cases h3:(t/8).testBit i <;> simp [h1]
noncomputable def zs6 {N i j x:ℕ} (hij:i < j) (hjN:j < N) (hx:x < 2^(8*2^N)) :
    Fn (KG N i j) x < 2^(8*2^N) ∧
    ∀ t < 8*2^N,(Fn (KG N i j) x).testBit t = x.testBit (8*JJ i j (t/8)+t % 8):=by
  have hb:=zrc hij hjN
  rcases hst:KG N i j with ⟨δ,m01⟩
  rw [hst] at hb; dsimp only at hb
  by_cases hx0:x = 0
  · subst hx0
    have h0:Fn (δ,m01) 0 = 0:=rfl
    rw [h0]
    exact ⟨Nat.two_pow_pos _,fun t _ =>by simp⟩
  · have hbf:Nat.beq x 0 = false:=Bool.eq_false_iff.mpr (fun h =>hx0 (Nat.eq_of_beq_eq_true h))
    have U9:∀ t,(Fn (δ,m01) x).testBit t =
        if t/8 < 2^N then x.testBit (8*JJ i j (t/8)+t % 8) else false:=by
      intro t
      set dIdx:=2^j - 2^i
      have hδ':δ = 8*dIdx:=hb.1
      unfold Fn; dsimp only
      rw [bindN_eq,hbf,if_neg Bool.false_ne_true,bindN_eq]
      rw [zdW,zdV,ZP,Qy,zdW,Qv,
        Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,hδ',hb.2,hb.2]
      have hnot_shl:∀ (hbad:(t/8).testBit j = false ∨ (t/8).testBit i = true),
          (decide (8*dIdx ≤ t) && ((x.testBit (t - 8*dIdx) ^^ x.testBit (8*dIdx+(t - 8*dIdx))) &&
            decide ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true))) = false:=by
        intro hbad
        by_cases hge:8*dIdx ≤ t
        · rw [decide_eq_true hge,Bool.true_and]
          have hne:¬ ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true):=by
            rintro ⟨_,hj',hi'⟩
            have he:JJ i j ((t - 8*dIdx)/8) = t/8:=by
              unfold JJ; rw [hi',hj']; simp only [Bool.true_eq_false,↓reduceIte]; dsimp [dIdx]; omega
            rcases hbad with hj0 | hi1
            · have hs:=zbd (idx:=(t - 8*dIdx)/8) hij j
              rw [he,if_neg (by omega),if_pos rfl,hi',hj0] at hs; cases hs
            · have hs:=zbd (idx:=(t - 8*dIdx)/8) hij i
              rw [he,if_pos rfl,hj',hi1] at hs; cases hs
          rw [decide_eq_false hne,Bool.and_false]
        · rw [decide_eq_false hge,Bool.false_and]
      by_cases hlt:t/8 < 2^N
      · rw [if_pos hlt]
        cases hj':(t/8).testBit j <;> cases hi':(t/8).testBit i
        · have hsw:JJ i j (t/8) = t/8:=by unfold JJ; rw [hi',hj']; rfl
          rw [hnot_shl (Or.inl hj'),decide_eq_false (by simp [hj',hi']),Bool.and_false,Bool.false_or,Bool.xor_false,hsw,Nat.div_add_mod]
        · have hsw:JJ i j (t/8) = t/8+dIdx:=by
            unfold JJ; rw [hi',hj']; simp only [Bool.true_eq_false,↓reduceIte]; rfl
          rw [hnot_shl (Or.inl hj'),decide_eq_true ⟨hlt,rfl,rfl⟩,Bool.and_true,Bool.or_false,
            ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,hsw]
          congr 1; omega
        · have hsw:JJ i j (t/8) = t/8 - dIdx:=by
            unfold JJ; rw [hi',hj']; simp only [Bool.false_eq_true,↓reduceIte]; rfl
          have hge:8*dIdx ≤ t:=by
            have VD:2^j ≤ t/8:=(zf4 hj').1
            have hdle:dIdx < 2^j:=Nat.sub_lt (Nat.two_pow_pos j) (Nat.two_pow_pos i)
            omega
          have hlt2:t/8 - dIdx < 2^N:=by rw [← hsw]; exact zf7 hij hjN hlt
          have hj2:(t/8 - dIdx).testBit j = false:=by
            have:=zbd (idx:=t/8) hij j; rw [hsw,if_neg (by omega),if_pos rfl,hi'] at this; exact this
          have hi2:(t/8 - dIdx).testBit i = true:=by
            have:=zbd (idx:=t/8) hij i; rw [hsw,if_pos rfl,hj'] at this; exact this
          have hsub_div:(t - 8*dIdx)/8 = t/8 - dIdx:=by omega
          rw [decide_eq_false (by simp [hj',hi']),Bool.and_false,Bool.false_or,decide_eq_true hge,Bool.true_and,
            hsub_div,decide_eq_true ⟨hlt2,hj2,hi2⟩,Bool.and_true,
            show 8*dIdx+(t - 8*dIdx) = t by omega,Bool.xor_comm (x.testBit (t - 8*dIdx)) (x.testBit t),
            ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,hsw]
          congr 1; omega
        · have hsw:JJ i j (t/8) = t/8:=by unfold JJ; rw [hi',hj']; rfl
          rw [hnot_shl (Or.inr hi'),decide_eq_false (by simp [hj',hi']),Bool.and_false,Bool.false_or,Bool.xor_false,hsw,Nat.div_add_mod]
      · rw [if_neg hlt]
        have hxF:x.testBit t = false:=Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        have h1:decide (t/8 < 2^N ∧ (t/8).testBit j = false ∧ (t/8).testBit i = true) = false:=by
          rw [decide_eq_false_iff_not]; intro h; exact hlt h.1
        have h2:(decide (8*dIdx ≤ t) && ((x.testBit (t - 8*dIdx) ^^ x.testBit (8*dIdx+(t - 8*dIdx))) &&
            decide ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true))) = false:=by
          by_cases hge:8*dIdx ≤ t
          · rw [decide_eq_true hge,Bool.true_and]
            have hne:¬ ((t - 8*dIdx)/8 < 2^N ∧ ((t - 8*dIdx)/8).testBit j = false ∧ ((t - 8*dIdx)/8).testBit i = true):=by
              rintro ⟨hl',hj',hi'⟩
              have he:JJ i j ((t - 8*dIdx)/8) = t/8:=by
                unfold JJ; rw [hi',hj']; simp only [Bool.true_eq_false,↓reduceIte]; dsimp [dIdx]; omega
              exact hlt (he ▸ zf7 hij hjN hl')
            rw [decide_eq_false hne,Bool.and_false]
          · rw [decide_eq_false hge,Bool.false_and]
        rw [hxF,h1,h2,Bool.and_false,Bool.or_false]; rfl
    refine ⟨?_,fun t ht =>by rw [U9 t,if_pos (by omega)]⟩
    by_contra! hge
    have Qo:0 < Fn (δ,m01) x/2^(8*2^N):=Nat.div_pos hge (Nat.two_pow_pos _)
    obtain ⟨q,hq⟩:=zgS (show Fn (δ,m01) x/2^(8*2^N) ≠ 0 by omega)
    have htb:(Fn (δ,m01) x).testBit (8*2^N+q) = true:=by
      rwa [Nat.testBit,Nat.shiftRight_eq_div_pow,pow_add,← Nat.div_div_eq_div_mul,← Nat.shiftRight_eq_div_pow,← Nat.testBit]
    rw [U9,if_neg (by omega)] at htb; cases htb
noncomputable def In (swaps:List (ℕ × ℕ)) (idx:ℕ):ℕ :=
  swaps.foldr (fun s acc =>JJ s.1 s.2 acc) idx
noncomputable def IQ (swaps:List (ℕ × ℕ)) (p:ℕ):ℕ :=
  swaps.foldl (fun cur s =>if cur = s.1 then s.2 else if cur = s.2 then s.1 else cur) p
noncomputable def zmb {N:ℕ} (swaps:List (ℕ × ℕ))
    (hsw:∀ s ∈ swaps,s.1 < s.2 ∧ s.2 < N) :
    ∀ idx < 2^N,In swaps idx < 2^N:=by
  induction swaps with
  | nil =>intro idx h; exact h
  | cons s rest ih =>
    intro idx zE
    have hs:=hsw s List.mem_cons_self
    have hr:=ih (fun t ht =>hsw t (List.mem_cons_of_mem _ ht)) idx zE
    exact zf7 hs.1 hs.2 hr
noncomputable def zmc (swaps:List (ℕ × ℕ))
    (hsw:∀ s ∈ swaps,s.1 < s.2) (idx:ℕ) :
    ∀ p,(In swaps idx).testBit p = idx.testBit (IQ swaps p):=by
  induction swaps with
  | nil =>intro p; rfl
  | cons s rest ih =>
    intro p
    have hs:=hsw s List.mem_cons_self
    have hr:=ih (fun t ht =>hsw t (List.mem_cons_of_mem _ ht))
    unfold In IQ at hr ⊢
    rw [List.foldr_cons,List.foldl_cons,zbd hs p]
    split_ifs with h1 h2
    · rw [hr s.2]
    · rw [hr s.1]
    · rw [hr p]
noncomputable def zma {N:ℕ} (swaps:List (ℕ × ℕ))
    (hsw:∀ s ∈ swaps,s.1 < s.2 ∧ s.2 < N) :
    ∀ p,N ≤ p → IQ swaps p = p:=by
  induction swaps with
  | nil =>intro p _; rfl
  | cons s rest ih =>
    intro p hp
    have hs:=hsw s List.mem_cons_self
    unfold IQ
    rw [List.foldl_cons,if_neg (by omega),if_neg (by omega)]
    exact ih (fun t ht =>hsw t (List.mem_cons_of_mem _ ht)) p hp
noncomputable def zs5 {N:ℕ} (swaps:List (ℕ × ℕ))
    (hsw:∀ s ∈ swaps,s.1 < s.2 ∧ s.2 < N) :
    ∀ x < 2^(8*2^N),
      Vy (swaps.map (fun s =>KG N s.1 s.2)) x < 2^(8*2^N) ∧
      ∀ t < 8*2^N,
        (Vy (swaps.map (fun s =>KG N s.1 s.2)) x).testBit t =
          x.testBit (8*In swaps (t/8)+t % 8):=by
  induction swaps with
  | nil =>
    intro x hx; refine ⟨hx,fun t _ =>?_⟩
    simp [Vy,In,Nat.div_add_mod]
  | cons s rest ih =>
    intro x hx
    have hs:=hsw s List.mem_cons_self
    obtain ⟨hy_lt,hy_bits⟩:=zs6 hs.1 hs.2 hx
    obtain ⟨hres_lt,hres_bits⟩:=ih (fun t ht =>hsw t (List.mem_cons_of_mem _ ht)) _ hy_lt
    refine ⟨hres_lt,fun t ht =>?_⟩
    rw [List.map_cons,Vy,hres_bits t ht]
    have hidx_lt:In rest (t/8) < 2^N :=
      zmb rest (fun q hq =>hsw q (List.mem_cons_of_mem _ hq)) (t/8) (by omega)
    rw [hy_bits _ (by omega)]
    have hd:(8*In rest (t/8)+t % 8)/8 = In rest (t/8):=by omega
    have hm:(8*In rest (t/8)+t % 8) % 8 = t % 8:=by omega
    rw [hd,hm]; rfl
noncomputable def testBit_pair (k a b p:ℕ) (hb:b < 2^k) :
    (a*2^k+b).testBit p = if p < k then b.testBit p else a.testBit (p - k):=by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow]
  by_cases hp:p < k
  · rw [if_pos hp,show 2^k = 2^p*2^(k - p) by rw [← pow_add,show p+(k - p) = k by omega],
      show a*(2^p*2^(k - p)) = 2^p*(a*2^(k - p)) by ring,Nat.mul_add_div (Nat.two_pow_pos p)]
    have hev:(a*2^(k - p)) % 2 = 0:=by
      rw [show k - p = (k - p - 1)+1 by omega,pow_succ,← Nat.mul_assoc,Nat.mul_mod_left]
    rw [Nat.and_comm,Nat.and_one_is_mod,Nat.add_mod,hev,Nat.zero_add,Nat.mod_mod,
      ← Nat.and_one_is_mod,Nat.and_comm,← Nat.shiftRight_eq_div_pow,← Nat.testBit]
  · rw [if_neg hp,show 2^p = 2^k*2^(p - k) by rw [← pow_add,show k+(p - k) = p by omega],
      ← Nat.div_div_eq_div_mul,Nat.mul_comm a (2^k),Nat.mul_add_div (Nat.two_pow_pos k),Nat.div_eq_of_lt hb,Nat.add_zero,
      ← Nat.shiftRight_eq_div_pow,← Nat.testBit]
noncomputable def zga (a b:ℕ) (swaps:List (ℕ × ℕ))
    (hsw:∀ s ∈ swaps,s.1 < s.2 ∧ s.2 < a+b)
    (hrot:∀ p:Fin (a+b),IQ swaps p.val = if p.val < b then p.val+a else p.val - b)
    (f:ℕ → ℕ) (hf:∀ r < 2^a,f r < 2^(8*2^b)) :
    Vy (swaps.map (fun s =>KG (a+b) s.1 s.2)) (word (2^(8*2^b)) (2^a) f) =
      word (2^(8*2^a)) (2^b) (fun c =>word (2^8) (2^a) (fun r =>(f r >>> (8*c)) % 256)):=by
  have h2a_pos:0 < 2^a:=Nat.two_pow_pos a
  have h2b_pos:0 < 2^b:=Nat.two_pow_pos b
  have h8a_pos:0 < 8*2^a:=by positivity
  have h8b_pos:0 < 8*2^b:=by positivity
  have hmul_pow_ab:(2^(8*2^b))^(2^a) = 2^(8*2^(a+b)):=by
    rw [← pow_mul,show 8*2^b*2^a = 8*(2^a*2^b) by ring,← pow_add]
  have hmul_pow_ba:(2^(8*2^a))^(2^b) = 2^(8*2^(a+b)):=by
    rw [← pow_mul,show 8*2^a*2^b = 8*(2^a*2^b) by ring,← pow_add]
  have hx_lt:word (2^(8*2^b)) (2^a) f < 2^(8*2^(a+b)):=by
    rw [← hmul_pow_ab]; exact QD (2^(8*2^b)) (2^a) f (Nat.two_pow_pos _) hf
  have hg_lt:∀ c < 2^b,word (2^8) (2^a) (fun r =>(f r >>> (8*c)) % 256) < 2^(8*2^a):=fun c _ =>by
    have h1:=QD (2^8) (2^a) (fun r =>(f r >>> (8*c)) % 256) (by decide) (fun r _ =>Nat.mod_lt _ (by decide))
    rwa [← pow_mul] at h1
  have hrhs_lt:word (2^(8*2^a)) (2^b) (fun c =>word (2^8) (2^a) (fun r =>(f r >>> (8*c)) % 256)) < 2^(8*2^(a+b)):=by
    rw [← hmul_pow_ba]; exact QD (2^(8*2^a)) (2^b) _ (Nat.two_pow_pos _) hg_lt
  obtain ⟨hlhs_lt,hbits⟩:=zs5 swaps hsw _ hx_lt
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht:t < 8*2^(a+b)
  · rw [hbits t ht]
    set c:=(t/8)/2^a
    set r:=(t/8) % 2^a
    have hc:c < 2^b:=by
      dsimp [c]; rw [Nat.div_lt_iff_lt_mul h2a_pos,Nat.mul_comm,← pow_add]; omega
    have hr:r < 2^a:=Nat.mod_lt _ h2a_pos
    have hidx_eq:t/8 = c*2^a+r:=by dsimp [c,r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have hsw_rot:In swaps (t/8) = r*2^b+c:=by
      rw [hidx_eq]
      apply Nat.eq_of_testBit_eq; intro p
      rw [zmc swaps (fun s hs =>(hsw s hs).1),testBit_pair b r c p hc]
      by_cases hpab:p < a+b
      · rw [hrot ⟨p,hpab⟩]
        by_cases hpb:p < b
        · rw [if_pos hpb,if_pos hpb,testBit_pair a c r (p+a) hr,if_neg (by omega),Nat.add_sub_cancel]
        · rw [if_neg hpb,if_neg hpb,testBit_pair a c r (p - b) hr,if_pos (by omega)]
      · rw [zma swaps hsw p (by omega),if_neg (by omega),testBit_pair a c r p hr,if_neg (by omega)]
        have h1:r < 2^(p - b):=hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have h2:c < 2^(p - a):=hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
    rw [hsw_rot,QI h8b_pos _ hf,QI h8a_pos _ hg_lt]
    have hd1:(8*(r*2^b+c)+t % 8)/(8*2^b) = r:=by
      have:8*(r*2^b+c)+t % 8 = (8*2^b)*r+(8*c+t % 8):=by ring
      rw [this,Nat.mul_add_div h8b_pos,Nat.div_eq_of_lt (by omega),Nat.add_zero]
    have hm1:(8*(r*2^b+c)+t % 8) % (8*2^b) = 8*c+t % 8:=by
      have:8*(r*2^b+c)+t % 8 = (8*2^b)*r+(8*c+t % 8):=by ring
      rw [this,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    have hd2:t/(8*2^a) = c:=by rw [← Nat.div_div_eq_div_mul]
    have hm2:t % (8*2^a) = 8*r+t % 8:=by
      have h1:t = (8*2^a)*c+(8*r+t % 8):=by
        calc t = 8*(t/8)+t % 8:=(Nat.div_add_mod t 8).symm
          _ = 8*(c*2^a+r)+t % 8:=by rw [hidx_eq]
          _ = (8*2^a)*c+(8*r+t % 8):=by ring
      conv_lhs =>rw [h1]
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    rw [hd1,hm1,hd2,hm2,decide_eq_true hr,decide_eq_true hc,Bool.true_and,Bool.true_and,
      QI (by decide:0 < 8) (fun i =>(f i >>> (8*c)) % 256) (fun i _ =>Nat.mod_lt _ (by decide))]
    have hd3:(8*r+t % 8)/8 = r:=by omega
    have hm3:(8*r+t % 8) % 8 = t % 8:=by omega
    rw [hd3,hm3,decide_eq_true hr,Bool.true_and,show (256:ℕ) = 2^8 by decide,
      Nat.testBit_mod_two_pow,decide_eq_true (by omega:t % 8 < 8),Bool.true_and,Nat.testBit_shiftRight]
  · rw [Nat.testBit_lt_two_pow (hlhs_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hrhs_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
noncomputable def IM (d:ℕ):ℕ → Kf → ℕ → zk
  | _,.dead,_ =>.leaf 0
  | 0,.liveLeaf,x =>.leaf x
  | k+1,.liveNode tL tR,x =>
    zb x fun x =>
    if Nat.beq x 0 then
      .node (IM d k tL 0) (IM d k tR 0)
    else
      zb (Nat.shiftLeft 8 (Nat.add d k)) fun halfBits =>
      zb (Nat.shiftRight x halfBits) fun hi =>
      let bL:=if tL.isDead then .leaf 0 else IM d k tL (Nat.sub x (Nat.shiftLeft hi halfBits))
      let bR:=if tR.isDead then .leaf 0 else IM d k tR hi
      .node bL bR
  | _,_,_ =>.leaf 0
noncomputable def K2 (d:ℕ):ℕ → Kf → ℕ → ℕ → ℕ → zk
  | _,.dead,_,_,_ =>.leaf 0
  | 0,.liveLeaf,x0,x1,x2 =>
    zb (Nat.shiftLeft 8 d) fun sh =>
    .leaf (Nat.add x0 (Nat.shiftLeft (Nat.add x1 (Nat.shiftLeft x2 sh)) sh))
  | k+1,.liveNode tL tR,x0,x1,x2 =>
    zb x0 fun x0 =>
    zb x1 fun x1 =>
    zb x2 fun x2 =>
    if Nat.beq x0 0 && Nat.beq x1 0 && Nat.beq x2 0 then
      .node (K2 d k tL 0 0 0) (K2 d k tR 0 0 0)
    else
      zb (Nat.shiftLeft 8 (Nat.add d k)) fun halfBits =>
      zb (Nat.shiftRight x0 halfBits) fun x0H =>
      zb (Nat.shiftRight x1 halfBits) fun x1H =>
      zb (Nat.shiftRight x2 halfBits) fun x2H =>
      let bL:=if tL.isDead then .leaf 0 else
        K2 d k tL
          (Nat.sub x0 (Nat.shiftLeft x0H halfBits))
          (Nat.sub x1 (Nat.shiftLeft x1H halfBits))
          (Nat.sub x2 (Nat.shiftLeft x2H halfBits))
      let bR:=if tR.isDead then .leaf 0 else
        K2 d k tR x0H x1H x2H
      .node bL bR
  | _,_,_,_,_ =>.leaf 0
noncomputable def zkj (k b:ℕ) :
    (List.range (k+1)).map (fun j =>b.testBit (k - j)) =
      b.testBit k :: (List.range k).map (fun j =>(b % 2^k).testBit (k - 1 - j)):=by
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.sub_zero,Function.comp_def]
  congr 1; apply List.map_congr_left; intro j hj
  have hlt:=List.mem_range.mp hj
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega:k - 1 - j < k),Bool.true_and,
      show k - (j+1) = k - 1 - j by omega]
noncomputable def zlf {k b:ℕ} (hb:b < 2^(k+1)) :
    b.testBit k = decide (2^k ≤ b):=by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  have hlt2:b/2^k < 2:=by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]; rw [pow_succ'] at hb; omega
  by_cases hge:2^k ≤ b
  · have hq1:b/2^k = 1:=by
      have h1:1 ≤ b/2^k:=(Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
      omega
    rw [hq1,decide_eq_true hge]; rfl
  · have hq0:b/2^k = 0:=Nat.div_eq_of_lt (by omega)
    rw [hq0,decide_eq_false hge]; rfl
noncomputable def zt1 (d:ℕ):∀ k b,b < 2^k →
    ∀ g:ℕ → ℕ,∀ t:Kf,
    (∀ c < 2^k,g c < 2^(8*2^d)) →
    ZO t ((List.range k).map (fun j =>b.testBit (k - 1 - j))) = true →
    VH ((List.range k).map (fun j =>b.testBit (k - 1 - j)))
      (IM d k t (word (2^(8*2^d)) (2^k) g)) = g b:=by
  intro k; induction k with
  | zero =>
    intro b hb g t _ hlive
    have hb0:b = 0:=by omega
    subst hb0
    cases t with
    | dead =>simp [ZO] at hlive
    | liveNode _ _ =>simp [ZO] at hlive
    | liveLeaf =>simp [IM,VH,word]
  | succ k ih =>
    intro b hb g t hg hlive
    have hpath:=zkj k b
    rw [show k+1 - 1 = k by omega] at hlive ⊢
    rw [hpath] at hlive ⊢
    cases t with
    | dead =>simp [ZO] at hlive
    | liveLeaf =>simp [ZO] at hlive
    | liveNode tL tR =>
      have h2k:0 < 2^k:=Nat.two_pow_pos k
      have hbitk:=zlf hb
      set X:=word (2^(8*2^d)) (2^(k+1)) g
      have hsplit:X = word (2^(8*2^d)) (2^k) g +
          (2^(8*2^d))^(2^k)*word (2^(8*2^d)) (2^k) (fun c =>g (2^k+c)):=by
        dsimp [X]; rw [pow_succ',show 2*2^k = 2^k+2^k by omega,Words.split]
      have hlo_lt:word (2^(8*2^d)) (2^k) g < (2^(8*2^d))^(2^k) :=
        QD _ _ _ (Nat.two_pow_pos _) (fun c hc =>hg c (by rw [pow_succ']; omega))
      have hhb:Nat.shiftLeft 8 (Nat.add d k) = (8*2^d)*2^k:=by
        simp only [ZP,Zg,Nat.shiftLeft_eq,pow_add]; ring
      have hpow_hb:2^((8*2^d)*2^k) = (2^(8*2^d))^(2^k):=by rw [pow_mul]
      by_cases hX0:X = 0
      · have hg0:∀ c < 2^(k+1),g c = 0:=fun c hc =>by
          have:=Kp (8*2^d) (2^(k+1)) g hg hc
          rw [← this]; dsimp [X] at hX0; rw [hX0]; simp [ZT]
        have hbt:Nat.beq X 0 = true:=by rw [hX0]; rfl
        unfold IM; rw [bindN_eq,hbt,if_pos rfl]
        have JD:word (2^(8*2^d)) (2^k) (fun _ =>0) = 0:=by simp [word]
        cases htb:b.testBit k
        · rw [htb] at hlive
          rw [VH,← JD,ih (b % 2^k) (Nat.mod_lt _ h2k) (fun _ =>0) tL (fun _ _ =>Nat.two_pow_pos _) hlive,hg0 b hb]
        · rw [htb] at hlive
          rw [VH,← JD,ih (b % 2^k) (Nat.mod_lt _ h2k) (fun _ =>0) tR (fun _ _ =>Nat.two_pow_pos _) hlive,hg0 b hb]
      · have hbf:Nat.beq X 0 = false:=Bool.eq_false_iff.mpr (fun h =>hX0 (Nat.eq_of_beq_eq_true h))
        unfold IM; rw [bindN_eq,hbf,if_neg Bool.false_ne_true]
        simp only [bindN_eq,hhb,Qv,ZP,ZN]
        have hhi:X >>> ((8*2^d)*2^k) = word (2^(8*2^d)) (2^k) (fun c =>g (2^k+c)):=by
          rw [Nat.shiftRight_eq_div_pow,hpow_hb,hsplit,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos _)),Nat.div_eq_of_lt hlo_lt,Nat.zero_add]
        have hlo:X - ((X >>> ((8*2^d)*2^k)) <<< ((8*2^d)*2^k)) = word (2^(8*2^d)) (2^k) g:=by
          rw [hhi,Nat.shiftLeft_eq,hpow_hb,Nat.mul_comm _ ((2^(8*2^d))^(2^k))]
          conv_lhs =>rw [hsplit]
          exact Nat.add_sub_cancel _ _
        cases htb:b.testBit k
        · rw [htb] at hlive
          have hblt:b < 2^k:=by rw [hbitk] at htb; by_contra! hge; rw [decide_eq_true hge] at htb; cases htb
          have htne:tL.isDead = false:=by cases tL <;> simp_all [ZO,Kf.isDead]
          rw [VH,htne,if_neg Bool.false_ne_true,hlo,
            ih (b % 2^k) (Nat.mod_lt _ h2k) g tL (fun c hc =>hg c (by rw [pow_succ']; omega)) hlive,
            Nat.mod_eq_of_lt hblt]
        · rw [htb] at hlive
          have hbge:2^k ≤ b:=by rw [hbitk] at htb; exact of_decide_eq_true htb
          have hbmod:b % 2^k = b - 2^k:=by
            have:b = (b - 2^k)+2^k:=by omega
            conv_lhs =>rw [this]; rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by rw [pow_succ'] at hb; omega)]
          have htne:tR.isDead = false:=by cases tR <;> simp_all [ZO,Kf.isDead]
          rw [VH,htne,if_neg Bool.false_ne_true,hhi,
            ih (b % 2^k) (Nat.mod_lt _ h2k) (fun c =>g (2^k+c)) tR (fun c hc =>hg (2^k+c) (by rw [pow_succ']; omega)) hlive,
            hbmod,Nat.add_sub_cancel' hbge]
noncomputable def zt0 (d:ℕ):∀ k b,b < 2^k →
    ∀ g0 g1 g2:ℕ → ℕ,∀ t:Kf,
    (∀ c < 2^k,g0 c < 2^(8*2^d)) →
    (∀ c < 2^k,g1 c < 2^(8*2^d)) →
    (∀ c < 2^k,g2 c < 2^(8*2^d)) →
    ZO t ((List.range k).map (fun j =>b.testBit (k - 1 - j))) = true →
    VH ((List.range k).map (fun j =>b.testBit (k - 1 - j)))
      (K2 d k t
        (word (2^(8*2^d)) (2^k) g0)
        (word (2^(8*2^d)) (2^k) g1)
        (word (2^(8*2^d)) (2^k) g2)) =
      g0 b+((g1 b+(g2 b <<< (8*2^d))) <<< (8*2^d)):=by
  intro k; induction k with
  | zero =>
    intro b hb g0 g1 g2 t _ _ _ hlive
    have hb0:b = 0:=by omega
    subst hb0
    cases t with
    | dead =>simp [ZO] at hlive
    | liveNode _ _ =>simp [ZO] at hlive
    | liveLeaf =>
      simp only [List.range_zero,List.map_nil,K2,bindN_eq,VH,word,
        Finset.range_one,Finset.sum_singleton,pow_zero,Nat.mul_one,
        Zg,ZP,Nat.shiftLeft_eq]
  | succ k ih =>
    intro b hb g0 g1 g2 t hg0 hg1 hg2 hlive
    have hpath:=zkj k b
    rw [show k+1 - 1 = k by omega] at hlive ⊢
    rw [hpath] at hlive ⊢
    cases t with
    | dead =>simp [ZO] at hlive
    | liveLeaf =>simp [ZO] at hlive
    | liveNode tL tR =>
      have h2k:0 < 2^k:=Nat.two_pow_pos k
      have hbitk:=zlf hb
      set X0:=word (2^(8*2^d)) (2^(k+1)) g0
      set X1:=word (2^(8*2^d)) (2^(k+1)) g1
      set X2:=word (2^(8*2^d)) (2^(k+1)) g2
      have hhb:Nat.shiftLeft 8 (Nat.add d k) = (8*2^d)*2^k:=by
        simp only [ZP,Zg,Nat.shiftLeft_eq,pow_add]; ring
      have hpow_hb:2^((8*2^d)*2^k) = (2^(8*2^d))^(2^k):=by rw [pow_mul]
      have hsplit_fn:∀ (g:ℕ → ℕ),(∀ c < 2^(k+1),g c < 2^(8*2^d)) →
          let X:=word (2^(8*2^d)) (2^(k+1)) g
          X >>> ((8*2^d)*2^k) = word (2^(8*2^d)) (2^k) (fun c =>g (2^k+c)) ∧
          X - ((X >>> ((8*2^d)*2^k)) <<< ((8*2^d)*2^k)) = word (2^(8*2^d)) (2^k) g:=by
        intro g hg; dsimp only
        have hsp:word (2^(8*2^d)) (2^(k+1)) g = word (2^(8*2^d)) (2^k) g +
            (2^(8*2^d))^(2^k)*word (2^(8*2^d)) (2^k) (fun c =>g (2^k+c)):=by
          rw [pow_succ',show 2*2^k = 2^k+2^k by omega,Words.split]
        have hlo_lt:=QD (2^(8*2^d)) (2^k) g (Nat.two_pow_pos _) (fun c hc =>hg c (by rw [pow_succ']; omega))
        have hhi:word (2^(8*2^d)) (2^(k+1)) g >>> ((8*2^d)*2^k) =
            word (2^(8*2^d)) (2^k) (fun c =>g (2^k+c)):=by
          rw [Nat.shiftRight_eq_div_pow,hpow_hb,hsp,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos _)),Nat.div_eq_of_lt hlo_lt,Nat.zero_add]
        refine ⟨hhi,?_⟩
        rw [hhi,Nat.shiftLeft_eq,hpow_hb,Nat.mul_comm _ ((2^(8*2^d))^(2^k))]
        conv_lhs =>rw [hsp]
        exact Nat.add_sub_cancel _ _
      by_cases zbG:(Nat.beq X0 0 && Nat.beq X1 0 && Nat.beq X2 0) = true
      · have h0':X0 = 0:=Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp zbG).1).1
        have h1':X1 = 0:=Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp zbG).1).2
        have h2':X2 = 0:=Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp zbG).2
        have hz_fn:∀ (g:ℕ → ℕ),(∀ c < 2^(k+1),g c < 2^(8*2^d)) →
            word (2^(8*2^d)) (2^(k+1)) g = 0 → g b = 0:=fun g hg hW0 =>by
          have:=Kp (8*2^d) (2^(k+1)) g hg hb
          rw [← this,hW0]; simp [ZT]
        have hb0:=hz_fn g0 hg0 h0'
        have hb1:=hz_fn g1 hg1 h1'
        have hb2:=hz_fn g2 hg2 h2'
        unfold K2; rw [bindN_eq,bindN_eq,bindN_eq,zbG,if_pos rfl]
        have JD:word (2^(8*2^d)) (2^k) (fun _ =>0) = 0:=by simp [word]
        cases htb:b.testBit k
        · rw [htb] at hlive
          rw [VH,← JD,ih (b % 2^k) (Nat.mod_lt _ h2k) (fun _ =>0) (fun _ =>0) (fun _ =>0) tL
            (fun _ _ =>Nat.two_pow_pos _) (fun _ _ =>Nat.two_pow_pos _) (fun _ _ =>Nat.two_pow_pos _) hlive,hb0,hb1,hb2]
        · rw [htb] at hlive
          rw [VH,← JD,ih (b % 2^k) (Nat.mod_lt _ h2k) (fun _ =>0) (fun _ =>0) (fun _ =>0) tR
            (fun _ _ =>Nat.two_pow_pos _) (fun _ _ =>Nat.two_pow_pos _) (fun _ _ =>Nat.two_pow_pos _) hlive,hb0,hb1,hb2]
      · have hbf:(Nat.beq X0 0 && Nat.beq X1 0 && Nat.beq X2 0) = false:=Bool.eq_false_iff.mpr zbG
        unfold K2; rw [bindN_eq,bindN_eq,bindN_eq,hbf,if_neg Bool.false_ne_true]
        simp only [bindN_eq,hhb,Qv,ZP,ZN]
        have hs0:=hsplit_fn g0 hg0
        have hs1:=hsplit_fn g1 hg1
        have hs2:=hsplit_fn g2 hg2
        cases htb:b.testBit k
        · rw [htb] at hlive
          have hblt:b < 2^k:=by rw [hbitk] at htb; by_contra! hge; rw [decide_eq_true hge] at htb; cases htb
          have htne:tL.isDead = false:=by cases tL <;> simp_all [ZO,Kf.isDead]
          rw [VH,htne,if_neg Bool.false_ne_true,hs0.2,hs1.2,hs2.2,
            ih (b % 2^k) (Nat.mod_lt _ h2k) g0 g1 g2 tL
              (fun c hc =>hg0 c (by rw [pow_succ']; omega))
              (fun c hc =>hg1 c (by rw [pow_succ']; omega))
              (fun c hc =>hg2 c (by rw [pow_succ']; omega)) hlive,
            Nat.mod_eq_of_lt hblt]
        · rw [htb] at hlive
          have hbge:2^k ≤ b:=by rw [hbitk] at htb; exact of_decide_eq_true htb
          have hbmod:b % 2^k = b - 2^k:=by
            have:b = (b - 2^k)+2^k:=by omega
            conv_lhs =>rw [this]; rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by rw [pow_succ'] at hb; omega)]
          have htne:tR.isDead = false:=by cases tR <;> simp_all [ZO,Kf.isDead]
          rw [VH,htne,if_neg Bool.false_ne_true,hs0.1,hs1.1,hs2.1,
            ih (b % 2^k) (Nat.mod_lt _ h2k)
              (fun c =>g0 (2^k+c)) (fun c =>g1 (2^k+c)) (fun c =>g2 (2^k+c)) tR
              (fun c hc =>hg0 (2^k+c) (by rw [pow_succ']; omega))
              (fun c hc =>hg1 (2^k+c) (by rw [pow_succ']; omega))
              (fun c hc =>hg2 (2^k+c) (by rw [pow_succ']; omega)) hlive,
            hbmod,Nat.add_sub_cancel' hbge]
noncomputable def EU:List (ℕ × ℕ):=[(9,18),(6,18),(6,15),(3,15),(3,12),(0,12),(10,19),(7,19),(7,16),(4,16),(4,13),(1,13),(11,20),(8,20),(8,17),(5,17),(5,14),(2,14)]
noncomputable def zcF:List (ℕ × ℕ):=[(9,18),(7,18),(7,16),(5,16),(5,14),(3,14),(3,12),(1,12),(1,10),(10,19),(8,19),(8,17),(6,17),(6,15),(4,15),(4,13),(2,13),(2,11),(0,11)]
noncomputable def zcE:List (ℕ × ℕ):=[(9,18),(8,18),(8,17),(7,17),(7,16),(6,16),(6,15),(5,15),(5,14),(4,14),(4,13),(3,13),(3,12),(2,12),(2,11),(1,11),(1,10),(0,10)]
noncomputable def zeb:(∀ s ∈ EU,s.1 < s.2 ∧ s.2 < 12+9) ∧
    (∀ p:Fin (12+9),IQ EU p.val = if p.val < 9 then p.val+12 else p.val - 9):=by decide
noncomputable def zld:(∀ s ∈ zcF,s.1 < s.2 ∧ s.2 < 11+9) ∧
    (∀ p:Fin (11+9),IQ zcF p.val = if p.val < 9 then p.val+11 else p.val - 9):=by decide
noncomputable def zlc:(∀ s ∈ zcE,s.1 < s.2 ∧ s.2 < 10+9) ∧
    (∀ p:Fin (10+9),IQ zcE p.val = if p.val < 9 then p.val+10 else p.val - 9):=by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Ph:{p:List (ℕ × ℕ) // p = EU.map (fun s =>KG 21 s.1 s.2)}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def IX:{p:List (ℕ × ℕ) // p = zcF.map (fun s =>KG 20 s.1 s.2)}:=⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def IW:{p:List (ℕ × ℕ) // p = zcE.map (fun s =>KG 19 s.1 s.2)}:=⟨_,rfl⟩

end BaseSieve

end B6f45

end
