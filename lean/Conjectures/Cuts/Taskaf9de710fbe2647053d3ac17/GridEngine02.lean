import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.GridEngine01

noncomputable section

namespace GridCheck64
open Finset B6f45 B6f45.Words B6f45.ShiftPack B6f45.AtomTuples B6f45.BinTransfer
open B6f45.CoarseShort B6f45.Center B6f45.Grid B6f45.NodeBase B6f45.ReqVecs
open B6f45.BaseSieve B6f45.BitCore B6f45.ScalarGuard B6f45.OuterKronecker
open B6f45.Edges B6f45.LogShort B6f45.RegTable B6f45.GridCheck
open ScanData64 AnalyticTail64 Center64 NodeBase64 RegTable64 ReqVecs64 BaseSieve64 ScalarGuard64

set_option maxHeartbeats 1200000 in
theorem zeB64 {W W2 W4 M4 QE s Jb w4 w5 w6 w7 B0 Y0 ZU Kq Kb UG : ℕ} {idxM : List ℕ}
    (hW1 : 26 ≤ W) (hW2 : W ≤ 27) (I8 : W2 = 2 * W) (zbT : W4 = 4 * W)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hw4 : 4 ≤ w4) (hw5 : 5 ≤ w5) (hw6 : 6 ≤ w6) (hw7 : 7 ≤ w7)
    (Eh : 1 ≤ M4) (zbO : M4 ≤ 69824) (zE : 2 * M4 ≤ 2 ^ QE) (I9 : Y0 < 2 ^ 69) (zr : Bool)
    (honesB0 : ZU = Nat.mul (zm W2 (2 * M4 + 8)) B0)
    (hmaskN : Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul W2 (2 * M4))) 1)
    (hmask2 : Kb = Nat.mul (zm W4 M4) (Nat.sub (Nat.shiftLeft 1 W2) 1))
    (hmaskW4 : UG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W4 M4)) 1)
    (hidxM : idxM = JG QE W2)
    {f2 f3 f4 f5 f6 f7 : ℕ → ℕ}
    (hf_neg : ∀ p < 4 * M4 + 16, 210 * f2 p + 105 * f4 p + 70 * f6 p < B0)
    (hf_t : ∀ p < 4 * M4 + 16, (2 * M4) * (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p)) < 2 ^ (2 * W))
    (hf_sw : ∀ p < 4 * M4 + 16, Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p + Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p < 2 ^ (2 * W))
    (hdw_lo : ∀ p < 4 * M4, Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p + Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p ≤
      (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (Jb + s * p))
    (hdw_hi : ∀ p < 4 * M4, (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (Jb + s * p) +
      (Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p + Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p) < 2 ^ 60) :
    ∃ pf : ℕ → ℕ,
      UV W2 W4 M4 QE s Jb (Qf s zr) (Qg s zr) (Qh s w4 zr) (Qi s w5 zr) (Qj s w6 zr) (Qk s w7 zr)
        ZU Kq Kb UG idxM zr Y0
        (word (2 ^ W2) (2 * M4 + 8) (fun r => f2 (2 * r))) (word (2 ^ W2) (2 * M4 + 8) (fun r => f2 (2 * r + 1)))
        (word (2 ^ W2) (2 * M4 + 8) (fun r => f3 (2 * r))) (word (2 ^ W2) (2 * M4 + 8) (fun r => f3 (2 * r + 1)))
        (word (2 ^ W2) (2 * M4 + 8) (fun r => f4 (2 * r))) (word (2 ^ W2) (2 * M4 + 8) (fun r => f4 (2 * r + 1)))
        (word (2 ^ W2) (2 * M4 + 8) (fun r => f5 (2 * r))) (word (2 ^ W2) (2 * M4 + 8) (fun r => f5 (2 * r + 1)))
        (word (2 ^ W2) (2 * M4 + 8) (fun r => f6 (2 * r))) (word (2 ^ W2) (2 * M4 + 8) (fun r => f6 (2 * r + 1)))
        (word (2 ^ W2) (2 * M4 + 8) (fun r => f7 (2 * r))) (word (2 ^ W2) (2 * M4 + 8) (fun r => f7 (2 * r + 1))) =
        (word (2 ^ W4) M4 (fun m => pf (4 * m)), word (2 ^ W4) M4 (fun m => pf (4 * m + 1)),
         word (2 ^ W4) M4 (fun m => pf (4 * m + 2)), word (2 ^ W4) M4 (fun m => pf (4 * m + 3))) ∧
      (∀ u < 4 * M4, pf u < 2 ^ 80) ∧
      (∀ u < 4 * M4, (pf u : ℤ) = (ZR B0 s Jb u : ℤ) + (Y0 : ℤ) +
          (140 * (∑ p ∈ range (u + 1), ((Jb : ℤ) - (rOf s 3 : ℤ) + (if zr then (3 * s : ℤ) else -(3 * s : ℤ)) + (s * p : ℤ)) * (f3 p : ℤ)) +
           84 * (∑ p ∈ range (u + 1), ((Jb : ℤ) - (rOf s 5 : ℤ) + (if zr then (w5 * s : ℤ) else -(w5 * s : ℤ)) + (s * p : ℤ)) * (f5 p : ℤ)) +
           60 * (∑ p ∈ range (u + 1), ((Jb : ℤ) - (rOf s 7 : ℤ) + (if zr then (w7 * s : ℤ) else -(w7 * s : ℤ)) + (s * p : ℤ)) * (f7 p : ℤ))) -
          (210 * (∑ p ∈ range (u + 1), ((Jb : ℤ) - (rOf s 2 : ℤ) + (if zr then -(2 * s : ℤ) else (2 * s : ℤ)) + (s * p : ℤ)) * (f2 p : ℤ)) +
           105 * (∑ p ∈ range (u + 1), ((Jb : ℤ) - (rOf s 4 : ℤ) + (if zr then -(w4 * s : ℤ) else (w4 * s : ℤ)) + (s * p : ℤ)) * (f4 p : ℤ)) +
           70 * (∑ p ∈ range (u + 1), ((Jb : ℤ) - (rOf s 6 : ℤ) + (if zr then -(w6 * s : ℤ) else (w6 * s : ℤ)) + (s * p : ℤ)) * (f6 p : ℤ)))) := by
  subst I8; subst zbT; subst honesB0; subst hmaskN; subst hmask2; subst hmaskW4; subst hidxM
  let d0 : ℕ → ℕ := fun p => B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)
  let sw : ℕ → ℕ := fun p => Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p + Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p
  let dw : ℕ → ℕ := fun p => if !zr then d0 p * (Jb + s * p) - sw p else d0 p * (Jb + s * p) + sw p
  let pf : ℕ → ℕ := fun u => Y0 + ∑ p ∈ range (u + 1), dw p
  have hd0_lt : ∀ p < 4 * M4 + 16, d0 p < 2 ^ (2 * W) := fun p hp => by
    have h1 := hf_t p hp; have h2 := Nat.le_mul_of_pos_left (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p)) (by omega : 0 < 2 * M4); dsimp only [d0]; omega
  have hdw_lt60 : ∀ p < 4 * M4, dw p < 2 ^ 60 := fun p hp => by have h := hdw_hi p hp; dsimp only [dw, d0, sw] at *; cases zr <;> simp <;> omega
  have hpf_lt80 : ∀ u < 4 * M4, pf u < 2 ^ 80 := fun u hu => by
    have ZM : ∑ p ∈ range (u + 1), dw p ≤ (u + 1) * 2 ^ 60 :=
      (Finset.sum_le_sum fun p hp => (hdw_lt60 p (by have := Finset.mem_range.mp hp; omega)).le).trans (by simp)
    have Vs : 2 ^ 69 + 4 * 69824 * 2 ^ 60 < 2 ^ 80 := by decide +kernel
    dsimp only [pf]; exact lt_of_le_of_lt (Nat.add_le_add I9.le (ZM.trans (Nat.mul_le_mul_right _ (by omega : u + 1 ≤ 4 * 69824)))) Vs
  have hpf_ltW4 : ∀ u < 4 * M4, pf u < 2 ^ (4 * W) := fun u hu => (hpf_lt80 u hu).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hmask_tr (g : ℕ → ℕ) (hg : ∀ r < 2 * M4 + 8, g r < 2 ^ (2 * W)) :
      Nat.land (word (2 ^ (2 * W)) (2 * M4 + 8) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (2 * W) (2 * M4))) 1) = word (2 ^ (2 * W)) (2 * M4) g := by
    rw [K5 g hg]; exact zT fun r hr => by rw [if_pos (by omega)]
  have hmulIdx (b : ℕ) (hb : b < 2) : Fg QE (JG QE (2 * W)) (word (2 ^ (2 * W)) (2 * M4) (fun r => d0 (2 * r + b))) =
      word (2 ^ (2 * W)) (2 * M4) (fun r => r * d0 (2 * r + b)) := by
    rw [Z9 zE, zfF (by omega) _ (fun r _ => by split_ifs with h; exact hd0_lt (2 * r + b) (by omega); exact Nat.two_pow_pos _)]
    have hc : word (2 ^ (2 * W)) (2 ^ QE) (fun r => r * (if r < 2 * M4 then d0 (2 * r + b) else 0)) =
        word (2 ^ (2 * W)) (2 ^ QE) (fun r => if r < 2 * M4 then r * d0 (2 * r + b) else 0) := zT fun r _ => by split_ifs <;> simp
    rw [hc, ← Z9 zE]
  have ht_lt : ∀ r < 2 * M4, ∀ b < 2, r * d0 (2 * r + b) < 2 ^ (2 * W) := fun r hr b hb =>
    lt_of_le_of_lt (Nat.mul_le_mul (by omega : r ≤ 2 * M4) (Nat.sub_le _ _)) (hf_t (2 * r + b) (by omega))
  have hmkDW_lane (c : ℕ) (hc : c < 4) :
      let J := if c % 2 = 0 then Jb else Nat.add Jb s
      (if !zr then Nat.sub (Nat.add (Nat.mul (word (2 ^ (4 * W)) M4 (fun m => d0 (4 * m + c))) J)
            (Nat.mul (Nat.mul 2 s) (word (2 ^ (4 * W)) M4 (fun m => (2 * m + c / 2) * d0 (4 * m + c)))))
            (word (2 ^ (4 * W)) M4 (fun m => sw (4 * m + c)))
        else Nat.add (Nat.add (Nat.mul (word (2 ^ (4 * W)) M4 (fun m => d0 (4 * m + c))) J)
            (Nat.mul (Nat.mul 2 s) (word (2 ^ (4 * W)) M4 (fun m => (2 * m + c / 2) * d0 (4 * m + c)))))
            (word (2 ^ (4 * W)) M4 (fun m => sw (4 * m + c)))) =
      word (2 ^ (4 * W)) M4 (fun m => dw (4 * m + c)) := by
    intro J
    have I9' : Nat.add (Nat.mul (word (2 ^ (4 * W)) M4 (fun m => d0 (4 * m + c))) J)
        (Nat.mul (Nat.mul 2 s) (word (2 ^ (4 * W)) M4 (fun m => (2 * m + c / 2) * d0 (4 * m + c)))) =
        word (2 ^ (4 * W)) M4 (fun m => d0 (4 * m + c) * (Jb + s * (4 * m + c))) := by
      rw [Zg, Zh, Zh, Zh, Nat.mul_comm (2 * s), ZQ, ZQ, Z2]
      refine zT fun m _ => ?_; dsimp only [J]; interval_cases c <;> simp <;> ring
    rw [I9']
    cases zr
    · simp only [Bool.not_false, ↓reduceIte, ZN]; rw [J4 _ _ _ _ (fun m hm => hdw_lo (4 * m + c) (by omega))]
      exact zT fun m _ => by dsimp only [dw]; simp only [Bool.not_false, ↓reduceIte]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Zg, Z2]
      exact zT fun m _ => by dsimp only [dw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨pf, ?_, hpf_lt80, ?_⟩
  · unfold UV; simp only [Kg, bindN_eq]
    rw [za7_64 (by omega) _ _ _ _ _ _ (fun r hr => by have := hf_neg (2 * r) (by omega); omega),
        za7_64 (by omega) _ _ _ _ _ _ (fun r hr => by have := hf_neg (2 * r + 1) (by omega); omega)]
    dsimp only
    change _ = _
    have hd0E : (fun r => B0 + (140 * f3 (2 * r) + 84 * f5 (2 * r) + 60 * f7 (2 * r)) - (210 * f2 (2 * r) + 105 * f4 (2 * r) + 70 * f6 (2 * r))) = fun r => d0 (2 * r) := rfl
    have hd0O : (fun r => B0 + (140 * f3 (2 * r + 1) + 84 * f5 (2 * r + 1) + 60 * f7 (2 * r + 1)) - (210 * f2 (2 * r + 1) + 105 * f4 (2 * r + 1) + 70 * f6 (2 * r + 1))) = fun r => d0 (2 * r + 1) := rfl
    have hswE : (fun r => Qf s zr * f2 (2 * r) + Qg s zr * f3 (2 * r) + Qh s w4 zr * f4 (2 * r) + Qi s w5 zr * f5 (2 * r) + Qj s w6 zr * f6 (2 * r) + Qk s w7 zr * f7 (2 * r)) = fun r => sw (2 * r) := rfl
    have hswO : (fun r => Qf s zr * f2 (2 * r + 1) + Qg s zr * f3 (2 * r + 1) + Qh s w4 zr * f4 (2 * r + 1) + Qi s w5 zr * f5 (2 * r + 1) + Qj s w6 zr * f6 (2 * r + 1) + Qk s w7 zr * f7 (2 * r + 1)) = fun r => sw (2 * r + 1) := rfl
    rw [hd0E, hd0O, hswE, hswO,
        hmask_tr _ (fun r hr => hd0_lt (2 * r) (by omega)), hmask_tr _ (fun r hr => hd0_lt (2 * r + 1) (by omega)),
        hmask_tr _ (fun r hr => hf_sw (2 * r) (by omega)), hmask_tr _ (fun r hr => hf_sw (2 * r + 1) (by omega))]
    have hme := hmulIdx 0 (by decide); simp only [Nat.add_zero] at hme
    have hmo := hmulIdx 1 (by decide); rw [hme, hmo]
    have hsp := fun (g : ℕ → ℕ) (hg : ∀ r < 2 * M4, g r < 2 ^ (2 * W)) => ER64 (W := 2 * W) (W2 := 4 * W) (M := M4) (by omega) (by omega) rfl g hg
    rw [hsp _ (fun r hr => hd0_lt (2 * r) (by omega)), hsp _ (fun r hr => hd0_lt (2 * r + 1) (by omega)),
        hsp _ (fun r hr => hf_sw (2 * r) (by omega)), hsp _ (fun r hr => hf_sw (2 * r + 1) (by omega)),
        hsp _ (fun r hr => by simpa only [Nat.add_zero] using ht_lt r hr 0 (by decide)), hsp _ (fun r hr => ht_lt r hr 1 (by decide))]
    dsimp only
    have h0 := hmkDW_lane 0 (by decide); have h1 := hmkDW_lane 1 (by decide)
    have h2 := hmkDW_lane 2 (by decide); have h3 := hmkDW_lane 3 (by decide)
    have hr0 : ∀ r, 2 * (2 * r) = 4 * r := fun r => by omega
    have hr1 : ∀ r, 2 * (2 * r) + 1 = 4 * r + 1 := fun r => by omega
    have hr2 : ∀ r, 2 * (2 * r + 1) = 4 * r + 2 := fun r => by omega
    have hr3 : ∀ r, 2 * (2 * r + 1) + 1 = 4 * r + 3 := fun r => by omega
    simp only [hr3, hr2, hr1, hr0]
    simp only [show (0 : ℕ) % 2 = 0 by decide, show (1 : ℕ) % 2 = 1 by decide, show (2 : ℕ) % 2 = 0 by decide,
      show (3 : ℕ) % 2 = 1 by decide, show (0 : ℕ) / 2 = 0 by decide, show (1 : ℕ) / 2 = 0 by decide,
      show (2 : ℕ) / 2 = 1 by decide, show (3 : ℕ) / 2 = 1 by decide, Nat.add_zero, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]; simp only [Zg, Z2]
    have hblk_add : Nat.add (word (2 ^ (4 * W)) M4 (fun m => dw (4 * m) + dw (4 * m + 1) + (dw (4 * m + 2) + dw (4 * m + 3)))) Y0 =
        word (2 ^ (4 * W)) M4 (fun m => if m = 0 then (dw 0 + dw 1 + (dw 2 + dw 3)) + Y0 else dw (4 * m) + dw (4 * m + 1) + (dw (4 * m + 2) + dw (4 * m + 3))) := zcJ Eh _ Y0
    have hsum_blk : ∀ k, ∑ m ∈ range k, (dw (4 * m) + dw (4 * m + 1) + (dw (4 * m + 2) + dw (4 * m + 3))) = ∑ p ∈ range (4 * k), dw p := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, show 4 * (k + 1) = 4 * k + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    have hsum_with_base : ∀ m < M4,
        ∑ t ∈ range (m + 1), (if t = 0 then (dw 0 + dw 1 + (dw 2 + dw 3)) + Y0 else dw (4 * t) + dw (4 * t + 1) + (dw (4 * t + 2) + dw (4 * t + 3))) = pf (4 * m + 3) := by
      intro m hm; rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one, if_pos rfl]
      have hrest : ∑ x ∈ range m, (if 1 + x = 0 then (dw 0 + dw 1 + (dw 2 + dw 3)) + Y0 else dw (4 * (1 + x)) + dw (4 * (1 + x) + 1) + (dw (4 * (1 + x) + 2) + dw (4 * (1 + x) + 3))) =
          ∑ x ∈ range m, (dw (4 * (1 + x)) + dw (4 * (1 + x) + 1) + (dw (4 * (1 + x) + 2) + dw (4 * (1 + x) + 3))) :=
        Finset.sum_congr rfl fun x _ => by rw [if_neg (by omega)]
      rw [hrest]; have hfull := hsum_blk (m + 1); rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one] at hfull
      dsimp only [pf]; rw [show 4 * m + 3 + 1 = 4 * (1 + m) by omega, ← hfull]; ring
    have Fd : ∑ t ∈ range M4, (if t = 0 then (dw 0 + dw 1 + (dw 2 + dw 3)) + Y0 else dw (4 * t) + dw (4 * t + 1) + (dw (4 * t + 2) + dw (4 * t + 3))) < 2 ^ (4 * W) - 1 := by
      rw [show M4 = (M4 - 1) + 1 by omega, hsum_with_base (M4 - 1) (by omega)]
      have h1 := hpf_lt80 (4 * (M4 - 1) + 3) (by omega)
      have h2 : 2 ^ 80 < 2 ^ (4 * 26) - 1 := by decide +kernel
      have h3 : 2 ^ (4 * 26) - 1 ≤ 2 ^ (4 * W) - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
      omega
    have hp3W : Words.prefixW (4 * W) M4 (word (2 ^ (4 * W)) M4 (fun m => dw (4 * m) + dw (4 * m + 1) + (dw (4 * m + 2) + dw (4 * m + 3))) + Y0) =
        word (2 ^ (4 * W)) M4 (fun m => pf (4 * m + 3)) := by rw [← Zg, hblk_add, zaZ (by omega) _ Fd]; exact zT fun m hm => hsum_with_base m hm
    rw [hp3W]
    have hprevW : Nat.land (Nat.shiftLeft (word (2 ^ (4 * W)) M4 (fun m => pf (4 * m + 3))) (4 * W))
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul (4 * W) M4)) 1) + Y0 =
        word (2 ^ (4 * W)) M4 (fun m => if m = 0 then Y0 else pf (4 * (m - 1) + 3)) := by
      have hsh1 : Nat.shiftLeft (word (2 ^ (4 * W)) M4 (fun m => pf (4 * m + 3))) (4 * W) =
          word (2 ^ (4 * W)) (1 + M4) (fun m => if m < 1 then 0 else pf (4 * (m - 1) + 3)) := by
        simpa only [Zh, Nat.mul_one] using Ft (w := 4 * W) (L := M4) (k := 1) (fun m => pf (4 * m + 3))
      rw [hsh1, K5 _ (fun m hm => by split_ifs with h; exact Nat.two_pow_pos _; exact hpf_ltW4 _ (by omega)), ← Zg, zcJ Eh]
      refine zT fun m hm => by by_cases h0 : m = 0; subst h0; simp [show 0 < 1 + M4 by omega]; rw [if_neg h0, if_pos (by omega), if_neg (by omega), if_neg h0]
    rw [hprevW]
    have hstep0 : ∀ m < M4, (if m = 0 then Y0 else pf (4 * (m - 1) + 3)) + dw (4 * m) = pf (4 * m) := fun m hm => by
      dsimp only [pf]; by_cases h0 : m = 0; subst h0; simp; rw [if_neg h0, show 4 * (m - 1) + 3 + 1 = 4 * m by omega, Finset.sum_range_succ]; ring
    have hstep1 : ∀ m < M4, pf (4 * m) + dw (4 * m + 1) = pf (4 * m + 1) := fun m _ => by dsimp only [pf]; rw [Finset.sum_range_succ (n := 4 * m + 1)]; ring
    have hstep2 : ∀ m < M4, pf (4 * m + 1) + dw (4 * m + 2) = pf (4 * m + 2) := fun m _ => by dsimp only [pf]; rw [Finset.sum_range_succ (n := 4 * m + 2)]; ring
    rw [Z2, zT hstep0, Z2, zT hstep1, Z2, zT hstep2]
  · intro u hu; dsimp only [pf, ZR]; push_cast
    have hterm : ∀ p ∈ range (u + 1), (dw p : ℤ) =
        (B0 : ℤ) * ((Jb : ℤ) + (s : ℤ) * (p : ℤ)) +
        (140 * (((Jb : ℤ) - (rOf s 3 : ℤ) + (if zr then (3 * s : ℤ) else -(3 * s : ℤ)) + (s * p : ℤ)) * (f3 p : ℤ)) +
         84 * (((Jb : ℤ) - (rOf s 5 : ℤ) + (if zr then (w5 * s : ℤ) else -(w5 * s : ℤ)) + (s * p : ℤ)) * (f5 p : ℤ)) +
         60 * (((Jb : ℤ) - (rOf s 7 : ℤ) + (if zr then (w7 * s : ℤ) else -(w7 * s : ℤ)) + (s * p : ℤ)) * (f7 p : ℤ))) -
        (210 * (((Jb : ℤ) - (rOf s 2 : ℤ) + (if zr then -(2 * s : ℤ) else (2 * s : ℤ)) + (s * p : ℤ)) * (f2 p : ℤ)) +
         105 * (((Jb : ℤ) - (rOf s 4 : ℤ) + (if zr then -(w4 * s : ℤ) else (w4 * s : ℤ)) + (s * p : ℤ)) * (f4 p : ℤ)) +
         70 * (((Jb : ℤ) - (rOf s 6 : ℤ) + (if zr then -(w6 * s : ℤ) else (w6 * s : ℤ)) + (s * p : ℤ)) * (f6 p : ℤ))) := fun p hp => by
      have hp' : p < 4 * M4 := by have := Finset.mem_range.mp hp; omega
      have h := zex64 (B0 := B0) hs1 hs4 hw4 hw5 hw6 hw7 zr p (f2 p) (f3 p) (f4 p) (f5 p) (f6 p) (f7 p)
        (by have := hf_neg p (by omega); omega) (hdw_lo p hp')
      dsimp only [dw, d0, sw] at h ⊢; push_cast at h ⊢; linarith only [h]
    rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem zbA64 {W W2 W4 M4 QE s Jb B0 ZU Kq Kb UG : ℕ} {idxM : List ℕ}
    (hW1 : 26 ≤ W) (hW2 : W ≤ 27) (I8 : W2 = 2 * W) (zbT : W4 = 4 * W)
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (Eh : 1 ≤ M4) (zbO : M4 ≤ 69824) (zE : 2 * M4 ≤ 2 ^ QE)
    (zbI : 0 < B0) (zbJ : (2 * M4) * B0 < 2 ^ (2 * W)) (zbH : B0 * (Jb + s * (4 * M4)) < 2 ^ 60)
    (honesB0 : ZU = Nat.mul (zm W2 (2 * M4 + 8)) B0) (hmaskN : Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul W2 (2 * M4))) 1)
    (hmask2 : Kb = Nat.mul (zm W4 M4) (Nat.sub (Nat.shiftLeft 1 W2) 1)) (hmaskW4 : UG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W4 M4)) 1)
    (hidxM : idxM = JG QE W2) :
    UV W2 W4 M4 QE s Jb (Qf s false) (Qg s false) (Qh s 4 false) (Qi s 5 false) (Qj s 6 false) (Qk s 7 false)
      ZU Kq Kb UG idxM false 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      (word (2 ^ W4) M4 (fun m => ZR B0 s Jb (4 * m)), word (2 ^ W4) M4 (fun m => ZR B0 s Jb (4 * m + 1)),
       word (2 ^ W4) M4 (fun m => ZR B0 s Jb (4 * m + 2)), word (2 ^ W4) M4 (fun m => ZR B0 s Jb (4 * m + 3))) := by
  have JD : (0 : ℕ) = word (2 ^ W2) (2 * M4 + 8) (fun _ => 0) := by simp [word]
  obtain ⟨pf, hpfW, _, hpfZ⟩ := zeB64 (W := W) (W2 := W2) (W4 := W4) (M4 := M4) (QE := QE) (s := s)
    (Jb := Jb) (w4 := 4) (w5 := 5) (w6 := 6) (w7 := 7) (B0 := B0) (Y0 := 0)
    hW1 hW2 I8 zbT hs1 hs4 le_rfl le_rfl le_rfl le_rfl Eh zbO zE (by decide +kernel) false
    honesB0 hmaskN hmask2 hmaskW4 hidxM
    (f2 := fun _ => 0) (f3 := fun _ => 0) (f4 := fun _ => 0) (f5 := fun _ => 0) (f6 := fun _ => 0) (f7 := fun _ => 0)
    (fun _ _ => by simpa using zbI) (fun _ _ => by simpa using zbJ) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun p hp => by simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]; exact lt_of_le_of_lt (Nat.mul_le_mul_left B0 (Nat.add_le_add_left (Nat.mul_le_mul_left s hp.le) Jb)) zbH)
  rw [← JD] at hpfW
  have hpf_eq : ∀ u < 4 * M4, pf u = ZR B0 s Jb u := fun u hu => by have hz := hpfZ u hu; simp at hz; exact_mod_cast hz
  rw [hpfW]; exact Prod.ext (zT fun m hm => hpf_eq _ (by omega))
    (Prod.ext (zT fun m hm => hpf_eq _ (by omega)) (Prod.ext (zT fun m hm => hpf_eq _ (by omega)) (zT fun m hm => hpf_eq _ (by omega))))

-- s=1 FF64 (M4=69824, Fg 18) and FG64 (M4=69824, Fg 17)
noncomputable def FF64 (Jb c2 c3 c4 c5 c6 c7 ZU YR Qs QL : ℕ) (Vw : List ℕ) (zr : Bool) (Y0 : ℕ)
    (e2 o2 e3 o3 e4 o4 e5 o5 e6 o6 e7 o7 : ℕ) : ℕ × ℕ :=
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 e2 e3 e4 e5 e6 e7) fun d0E swE =>
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 o2 o3 o4 o5 o6 o7) fun d0O swO =>
  zb (Nat.land d0E YR) fun dE =>
  zb (Nat.land (Nat.shiftLeft d0O 52) YR) fun dO =>
  zb (Nat.land swE YR) fun sE =>
  zb (Nat.land (Nat.shiftLeft swO 52) YR) fun sO =>
  zb (Nat.add dE dO) fun dSum =>
  zb (Nat.add sE sO) fun swSum =>
  zb (Fg 18 Vw dSum) fun t =>
  Yq (QO 52 Qs dSum) fun ds0 ds1 =>
  Yq (QO 52 Qs dE) fun de0 de1 =>
  Yq (QO 52 Qs swSum) fun sw0 sw1 =>
  Yq (QO 52 Qs t) fun t0 t1 =>
  let jm1 := Nat.sub Jb 1
  let mkPair (ds de sw tt : ℕ) : ℕ :=
    zb (Nat.add (Nat.add (Nat.mul ds jm1) de) (Nat.mul 2 tt)) fun base =>
    if !zr then Nat.sub base sw else Nat.add base sw
  zb (mkPair ds0 de0 sw0 t0) fun dw0 =>
  zb (mkPair ds1 de1 sw1 t1) fun dw1 =>
  zb (Nat.add dw0 dw1) fun blkSum =>
  zb (Words.prefixW 104 69824 (Nat.add blkSum Y0)) fun p2 =>
  zb (Nat.add (Nat.land (Nat.shiftLeft p2 104) QL) Y0) fun prev =>
  zb (Nat.add prev dw0) fun p0 =>
  (p0, p2)

set_option maxHeartbeats 1200000 in
theorem zeC64 {Jb w4 w5 w6 w7 B0 Y0 ZU Kq Qs QL : ℕ} {idxM : List ℕ}
    (zbN : 1 ≤ Jb) (hw4 : 4 ≤ w4) (hw5 : 5 ≤ w5) (hw6 : 6 ≤ w6) (hw7 : 7 ≤ w7)
    (I9 : Y0 < 2 ^ 69) (zr : Bool)
    (honesB0 : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) B0)
    (hmaskN : Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1)
    (hmask2 : Qs = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hmask104 : QL = Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 69824)) 1)
    (hidxM : idxM = JG 18 52)
    {f2 f3 f4 f5 f6 f7 : ℕ → ℕ}
    (hf_neg : ∀ p < 4 * 69824 + 16, 210 * f2 p + 105 * f4 p + 70 * f6 p < B0)
    (hf_t : ∀ p < 4 * 69824 + 16, (2 * 69824) * (2 * (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p))) < 2 ^ 52)
    (hf_sw : ∀ p < 4 * 69824 + 16, 2 * (Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p) < 2 ^ 52)
    (hdw_lo : ∀ p < 4 * 69824, Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p ≤
      (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (Jb + p))
    (hdw_hi : ∀ p < 4 * 69824, (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (Jb + p) +
      (Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p) < 2 ^ 60) :
    ∃ pf : ℕ → ℕ,
      FF64 Jb (Qf 1 zr) (Qg 1 zr) (Qh 1 w4 zr) (Qi 1 w5 zr) (Qj 1 w6 zr) (Qk 1 w7 zr) ZU Kq Qs QL idxM zr Y0
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f2 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f2 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f3 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f3 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f4 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f4 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f5 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f5 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f6 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f6 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f7 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f7 (2 * r + 1))) =
        (word (2 ^ 104) 69824 (fun m => pf (4 * m)), word (2 ^ 104) 69824 (fun m => pf (4 * m + 2))) ∧
      (∀ u < 4 * 69824, pf u < 2 ^ 80) ∧
      (∀ u < 4 * 69824, (pf u : ℤ) = (ZR B0 1 Jb u : ℤ) + (Y0 : ℤ) +
          (140 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then (3 : ℤ) else -(3 : ℤ)) + (p : ℤ)) * (f3 p : ℤ)) +
           84 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then (w5 : ℤ) else -(w5 : ℤ)) + (p : ℤ)) * (f5 p : ℤ)) +
           60 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then (w7 : ℤ) else -(w7 : ℤ)) + (p : ℤ)) * (f7 p : ℤ))) -
          (210 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then -(2 : ℤ) else (2 : ℤ)) + (p : ℤ)) * (f2 p : ℤ)) +
           105 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then -(w4 : ℤ) else (w4 : ℤ)) + (p : ℤ)) * (f4 p : ℤ)) +
           70 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then -(w6 : ℤ) else (w6 : ℤ)) + (p : ℤ)) * (f6 p : ℤ)))) := by
  subst honesB0; subst hmaskN; subst hmask2; subst hmask104; subst hidxM
  let d0 : ℕ → ℕ := fun p => B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)
  let sw : ℕ → ℕ := fun p => Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p
  let dw : ℕ → ℕ := fun p => if !zr then d0 p * (Jb + p) - sw p else d0 p * (Jb + p) + sw p
  let pf : ℕ → ℕ := fun u => Y0 + ∑ p ∈ range (u + 1), dw p
  let dE : ℕ → ℕ := fun r => d0 (2 * r); let dO : ℕ → ℕ := fun r => if r = 0 then 0 else d0 (2 * r - 1)
  let sE : ℕ → ℕ := fun r => sw (2 * r); let sO : ℕ → ℕ := fun r => if r = 0 then 0 else sw (2 * r - 1)
  let dSum : ℕ → ℕ := fun r => dE r + dO r; let swSum : ℕ → ℕ := fun r => sE r + sO r
  let pairDW : ℕ → ℕ := fun r => if r = 0 then dw 0 else dw (2 * r - 1) + dw (2 * r)
  have hd0_half : ∀ p < 4 * 69824 + 16, (2 * 69824) * (2 * d0 p) < 2 ^ 52 := fun p hp =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))) (hf_t p hp)
  have hd0_lt : ∀ p < 4 * 69824 + 16, d0 p < 2 ^ 52 := fun p hp => by have := hd0_half p hp; omega
  have hsw_lt : ∀ p < 4 * 69824 + 16, sw p < 2 ^ 52 := fun p hp => by have := hf_sw p hp; dsimp only [sw] at *; omega
  have hdSum_t : ∀ r < 2 * 69824, r * dSum r < 2 ^ 52 ∧ dSum r < 2 ^ 52 := fun r hr => by
    have hE := hd0_half (2 * r) (by omega)
    have hO : (2 * 69824) * (2 * dO r) < 2 ^ 52 := by dsimp only [dO]; split_ifs; simp; exact hd0_half (2 * r - 1) (by omega)
    have h1 : (2 * 69824) * dSum r < 2 ^ 52 := by
      have h2 : 2 * ((2 * 69824) * dSum r) = (2 * 69824) * (2 * dE r) + (2 * 69824) * (2 * dO r) := by dsimp only [dSum]; ring
      dsimp only [dE] at h2; omega
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : r ≤ 2 * 69824)) h1, lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h1⟩
  have hswSum_lt : ∀ r < 2 * 69824, swSum r < 2 ^ 52 := fun r hr => by
    have hE := hf_sw (2 * r) (by omega)
    have hO : 2 * sO r < 2 ^ 52 := by dsimp only [sO]; split_ifs; simp; exact hf_sw (2 * r - 1) (by omega)
    dsimp only [swSum, sE, sw] at *; omega
  have hdw_lt60 : ∀ p < 4 * 69824, dw p < 2 ^ 60 := fun p hp => by have h := hdw_hi p hp; dsimp only [dw, d0, sw] at *; cases zr <;> simp <;> omega
  have hpf_lt80 : ∀ u < 4 * 69824, pf u < 2 ^ 80 := fun u hu => by
    have ZM : ∑ p ∈ range (u + 1), dw p ≤ (u + 1) * 2 ^ 60 :=
      (Finset.sum_le_sum fun p hp => (hdw_lt60 p (by have := Finset.mem_range.mp hp; omega)).le).trans (by simp)
    dsimp only [pf]; exact lt_of_le_of_lt (Nat.add_le_add I9.le (ZM.trans (Nat.mul_le_mul_right _ (by omega : u + 1 ≤ 4 * 69824)))) (by decide +kernel)
  have hpf_lt104 : ∀ u < 4 * 69824, pf u < 2 ^ 104 := fun u hu => (hpf_lt80 u hu).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hpair_eq : ∀ r < 2 * 69824, (if !zr then (dSum r * (Jb - 1) + dE r + 2 * (r * dSum r)) - swSum r else (dSum r * (Jb - 1) + dE r + 2 * (r * dSum r)) + swSum r) = pairDW r := fun r hr => by
    by_cases h0 : r = 0
    · subst h0; have hB : dSum 0 * (Jb - 1) + dE 0 + 2 * (0 * dSum 0) = d0 0 * (Jb + 0) := by
        dsimp only [dSum, dE, dO]; simp only [↓reduceIte, Nat.add_zero, Nat.zero_mul, Nat.mul_zero]
        have : Jb = (Jb - 1) + 1 := by omega
        conv_rhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
      have hS : swSum 0 = sw 0 := by dsimp only [swSum, sE, sO]; simp
      dsimp only [pairDW, dw]; rw [if_pos rfl, hB, hS]
    · have hB : dSum r * (Jb - 1) + dE r + 2 * (r * dSum r) = d0 (2 * r - 1) * (Jb + (2 * r - 1)) + d0 (2 * r) * (Jb + 2 * r) := by
        dsimp only [dSum, dE, dO]; rw [if_neg h0]; zify [zbN, show 1 ≤ 2 * r by omega]; ring
      have hS : swSum r = sw (2 * r - 1) + sw (2 * r) := by dsimp only [swSum, sE, sO]; rw [if_neg h0]; ring
      have hlo1 := hdw_lo (2 * r - 1) (by omega); have hlo2 := hdw_lo (2 * r) (by omega)
      dsimp only [pairDW, dw]; rw [if_neg h0, hB, hS]; dsimp only [d0, sw]; cases zr <;> simp <;> omega
  have hsum_pair : ∀ k, ∑ r ∈ range (k + 1), pairDW r = ∑ p ∈ range (2 * k + 1), dw p := by
    intro k; induction k with
    | zero => simp [pairDW]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ (n := (2 * k + 1) + 1), Finset.sum_range_succ (n := 2 * k + 1)]
      dsimp only [pairDW]; rw [if_neg (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
  have hmask_tr (g : ℕ → ℕ) (hg : ∀ r < 2 * 69824 + 8, g r < 2 ^ 52) :
      Nat.land (word (2 ^ 52) (2 * 69824 + 8) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1) = word (2 ^ 52) (2 * 69824) g := by
    rw [K5 g hg]; exact zT fun r hr => by rw [if_pos (by omega)]
  have hmask_shl (g : ℕ → ℕ) (hg : ∀ r < 2 * 69824 + 8, g r < 2 ^ 52) :
      Nat.land (Nat.shiftLeft (word (2 ^ 52) (2 * 69824 + 8) g) 52) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1) =
        word (2 ^ 52) (2 * 69824) (fun r => if r = 0 then 0 else g (r - 1)) := by
    have hsh1 : Nat.shiftLeft (word (2 ^ 52) (2 * 69824 + 8) g) 52 = word (2 ^ 52) (1 + (2 * 69824 + 8)) (fun r => if r < 1 then 0 else g (r - 1)) := by
      simpa only [Zh, Nat.mul_one] using Ft (w := 52) (L := 2 * 69824 + 8) (k := 1) g
    rw [hsh1, K5 _ (fun r hr => by split_ifs with h; exact Nat.two_pow_pos 52; exact hg (r - 1) (by omega))]
    exact zT fun r hr => by by_cases h0 : r = 0; subst h0; simp; rw [if_pos (by omega), if_neg (by omega), if_neg h0]
  have hmulIdx : Fg 18 (JG 18 52) (word (2 ^ 52) (2 * 69824) dSum) = word (2 ^ 52) (2 * 69824) (fun r => r * dSum r) := by
    rw [Z9 (by decide : 2 * 69824 ≤ 2 ^ 18), zfF (by decide) _ (fun r _ => by split_ifs with h; exact (hdSum_t r h).2; exact Nat.two_pow_pos _)]
    have hc : word (2 ^ 52) (2 ^ 18) (fun r => r * (if r < 2 * 69824 then dSum r else 0)) =
        word (2 ^ 52) (2 ^ 18) (fun r => if r < 2 * 69824 then r * dSum r else 0) := zT fun r _ => by split_ifs <;> simp
    rw [hc, ← Z9 (by decide : 2 * 69824 ≤ 2 ^ 18)]
  have hmkP (c : ℕ) (hc : c < 2) :
      (if !zr then Nat.sub (Nat.add (Nat.add (Nat.mul (word (2 ^ 104) 69824 (fun m => dSum (2 * m + c))) (Nat.sub Jb 1))
                (word (2 ^ 104) 69824 (fun m => dE (2 * m + c))))
                (Nat.mul 2 (word (2 ^ 104) 69824 (fun m => (2 * m + c) * dSum (2 * m + c)))))
                (word (2 ^ 104) 69824 (fun m => swSum (2 * m + c)))
       else Nat.add (Nat.add (Nat.add (Nat.mul (word (2 ^ 104) 69824 (fun m => dSum (2 * m + c))) (Nat.sub Jb 1))
                (word (2 ^ 104) 69824 (fun m => dE (2 * m + c))))
                (Nat.mul 2 (word (2 ^ 104) 69824 (fun m => (2 * m + c) * dSum (2 * m + c)))))
                (word (2 ^ 104) 69824 (fun m => swSum (2 * m + c)))) =
      word (2 ^ 104) 69824 (fun m => pairDW (2 * m + c)) := by
    simp only [Zg, Zh, ZN, ZQ, Z2]; rw [Nat.mul_comm 2 (word (2 ^ 104) 69824 _), ZQ, Z2]
    have hbaseW : word (2 ^ 104) 69824 (fun m => dSum (2 * m + c) * (Jb - 1) + dE (2 * m + c) + (2 * m + c) * dSum (2 * m + c) * 2) =
        word (2 ^ 104) 69824 (fun m => dSum (2 * m + c) * (Jb - 1) + dE (2 * m + c) + 2 * ((2 * m + c) * dSum (2 * m + c))) := zT fun m _ => by ring
    rw [hbaseW]
    cases zr
    · simp only [Bool.not_false, ↓reduceIte]
      have hle : ∀ m < 69824, swSum (2 * m + c) ≤ dSum (2 * m + c) * (Jb - 1) + dE (2 * m + c) + 2 * ((2 * m + c) * dSum (2 * m + c)) := fun m hm => by
        set r := 2 * m + c; have hr : r < 2 * 69824 := by omega
        by_cases h0 : r = 0
        · rw [h0]; dsimp only [dSum, dE, dO, swSum, sE, sO]; simp
          have h1 := hdw_lo 0 (by omega); have hJ : d0 0 * (Jb - 1) + d0 0 = d0 0 * Jb := by zify [zbN]; ring
          rw [hJ]; dsimp only [d0, sw] at *; omega
        · have hB : dSum r * (Jb - 1) + dE r + 2 * (r * dSum r) = d0 (2 * r - 1) * (Jb + (2 * r - 1)) + d0 (2 * r) * (Jb + 2 * r) := by
            dsimp only [dSum, dE, dO]; rw [if_neg h0]; zify [zbN, show 1 ≤ 2 * r by omega]; ring
          have hS : swSum r = sw (2 * r - 1) + sw (2 * r) := by dsimp only [swSum, sE, sO]; rw [if_neg h0]; ring
          have h1 := hdw_lo (2 * r - 1) (by omega); have h2 := hdw_lo (2 * r) (by omega); rw [hB, hS]; dsimp only [d0, sw] at *; omega
      rw [J4 _ _ _ _ hle]; exact zT fun m hm => by simpa only [Bool.not_false, ↓reduceIte] using hpair_eq (2 * m + c) (by omega)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [Z2]
      exact zT fun m hm => by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hpair_eq (2 * m + c) (by omega)
  refine ⟨pf, ?_, hpf_lt80, ?_⟩
  · unfold FF64; simp only [Kg, bindN_eq]
    rw [za7_64 (by decide) _ _ _ _ _ _ (fun r hr => by have := hf_neg (2 * r) (by omega); omega),
        za7_64 (by decide) _ _ _ _ _ _ (fun r hr => by have := hf_neg (2 * r + 1) (by omega); omega)]
    dsimp only
    rw [hmask_tr _ (fun r hr => hd0_lt (2 * r) (by omega)), hmask_shl _ (fun r hr => hd0_lt (2 * r + 1) (by omega)),
        hmask_tr _ (fun r hr => hsw_lt (2 * r) (by omega)), hmask_shl _ (fun r hr => hsw_lt (2 * r + 1) (by omega))]
    have hdO_c : (fun r => if r = 0 then 0 else d0 (2 * (r - 1) + 1)) = dO := funext fun r => by dsimp only [dO]; split_ifs; rfl; exact congrArg d0 (by omega)
    have hsO_c : (fun r => if r = 0 then 0 else sw (2 * (r - 1) + 1)) = sO := funext fun r => by dsimp only [sO]; split_ifs; rfl; exact congrArg sw (by omega)
    have hwdSum : Nat.add (word (2 ^ 52) (2 * 69824) (fun r => d0 (2 * r))) (word (2 ^ 52) (2 * 69824) dO) = word (2 ^ 52) (2 * 69824) dSum := by rw [Zg, Z2]
    have hwswSum : Nat.add (word (2 ^ 52) (2 * 69824) (fun r => sw (2 * r))) (word (2 ^ 52) (2 * 69824) sO) = word (2 ^ 52) (2 * 69824) swSum := by rw [Zg, Z2]
    have hwdE : word (2 ^ 52) (2 * 69824) (fun r => d0 (2 * r)) = word (2 ^ 52) (2 * 69824) dE := rfl
    rw [hdO_c, hsO_c, hwdSum, hwswSum, hwdE, hmulIdx]
    have hsp := fun (g : ℕ → ℕ) (hg : ∀ r < 2 * 69824, g r < 2 ^ 52) => ER64 (W := 52) (W2 := 104) (M := 69824) (by decide) (by decide) rfl g hg
    rw [hsp dSum (fun r hr => (hdSum_t r hr).2), hsp dE (fun r hr => hd0_lt (2 * r) (by omega)), hsp swSum hswSum_lt, hsp (fun r => r * dSum r) (fun r hr => (hdSum_t r hr).1)]
    dsimp only
    have h0 := hmkP 0 (by decide); have h1 := hmkP 1 (by decide); simp only [Nat.add_zero] at h0
    have hblk_sum : Nat.add (word (2 ^ 104) 69824 (fun m => pairDW (2 * m))) (word (2 ^ 104) 69824 (fun m => pairDW (2 * m + 1))) =
        word (2 ^ 104) 69824 (fun m => pairDW (2 * m) + pairDW (2 * m + 1)) := by rw [Zg, Z2]
    rw [h0, h1, hblk_sum]
    have hblk_add := zcJ (by decide : 1 ≤ 69824) (w := 104) (fun m => pairDW (2 * m) + pairDW (2 * m + 1)) Y0
    have hsum_blk : ∀ k, ∑ m ∈ range k, (pairDW (2 * m) + pairDW (2 * m + 1)) = ∑ r ∈ range (2 * k), pairDW r := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    have hsum_with_base : ∀ m < 69824, ∑ t ∈ range (m + 1), (if t = 0 then (pairDW 0 + pairDW 1) + Y0 else pairDW (2 * t) + pairDW (2 * t + 1)) = pf (4 * m + 2) := by
      intro m hm; rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one, if_pos rfl]
      have hrest : ∑ x ∈ range m, (if 1 + x = 0 then (pairDW 0 + pairDW 1) + Y0 else pairDW (2 * (1 + x)) + pairDW (2 * (1 + x) + 1)) =
          ∑ x ∈ range m, (pairDW (2 * (1 + x)) + pairDW (2 * (1 + x) + 1)) := Finset.sum_congr rfl fun x _ => by rw [if_neg (by omega)]
      rw [hrest]; have hfull := hsum_blk (m + 1); rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one] at hfull
      dsimp only [pf]; have hp := hsum_pair (2 * m + 1)
      rw [show 2 * (2 * m + 1) + 1 = 4 * m + 2 + 1 by omega, show 2 * m + 1 + 1 = 2 * (1 + m) by omega] at hp; rw [← hp, ← hfull]; ring
    have Fd : ∑ t ∈ range 69824, (if t = 0 then (pairDW 0 + pairDW 1) + Y0 else pairDW (2 * t) + pairDW (2 * t + 1)) < 2 ^ 104 - 1 := by
      rw [show (69824 : ℕ) = 69823 + 1 by decide, hsum_with_base 69823 (by decide)]
      exact lt_trans (hpf_lt80 (4 * 69823 + 2) (by decide)) (by decide +kernel)
    have hp2W : Words.prefixW 104 69824 (Nat.add (word (2 ^ 104) 69824 (fun m => pairDW (2 * m) + pairDW (2 * m + 1))) Y0) =
        word (2 ^ 104) 69824 (fun m => pf (4 * m + 2)) := by rw [hblk_add, zaZ (by decide) _ Fd]; exact zT fun m hm => hsum_with_base m hm
    rw [hp2W]
    have hprevW : Nat.add (Nat.land (Nat.shiftLeft (word (2 ^ 104) 69824 (fun m => pf (4 * m + 2))) 104) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 69824)) 1)) Y0 =
        word (2 ^ 104) 69824 (fun m => if m = 0 then Y0 else pf (4 * (m - 1) + 2)) := by
      have hsh1 : Nat.shiftLeft (word (2 ^ 104) 69824 (fun m => pf (4 * m + 2))) 104 = word (2 ^ 104) (1 + 69824) (fun m => if m < 1 then 0 else pf (4 * (m - 1) + 2)) := by
        simpa only [Zh, Nat.mul_one] using Ft (w := 104) (L := 69824) (k := 1) (fun m => pf (4 * m + 2))
      rw [hsh1, K5 _ (fun m hm => by split_ifs with h; exact Nat.two_pow_pos _; exact hpf_lt104 _ (by omega)), zcJ (by decide : 1 ≤ 69824)]
      exact zT fun m hm => by by_cases h0 : m = 0; subst h0; simp; rw [if_neg h0, if_pos (by omega), if_neg (by omega), if_neg h0]
    rw [hprevW, Zg, Z2, Prod.mk.injEq]; refine ⟨zT fun m hm => ?_, rfl⟩
    dsimp only [pf]; by_cases h0 : m = 0
    · subst h0; simp [pairDW]
    · rw [if_neg h0, show 4 * (m - 1) + 2 + 1 = 4 * m - 1 by omega]
      dsimp only [pairDW]; rw [if_neg (by omega), show 2 * (2 * m) = 4 * m by omega, show 4 * m + 1 = (4 * m - 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, show 4 * m - 1 + 1 = 4 * m by omega]; ring
  · intro u hu; dsimp only [pf, ZR]; push_cast
    have hterm : ∀ p ∈ range (u + 1), (dw p : ℤ) =
        (B0 : ℤ) * ((Jb : ℤ) + (p : ℤ)) +
        (140 * (((Jb : ℤ) + (if zr then (3 : ℤ) else -(3 : ℤ)) + (p : ℤ)) * (f3 p : ℤ)) +
         84 * (((Jb : ℤ) + (if zr then (w5 : ℤ) else -(w5 : ℤ)) + (p : ℤ)) * (f5 p : ℤ)) +
         60 * (((Jb : ℤ) + (if zr then (w7 : ℤ) else -(w7 : ℤ)) + (p : ℤ)) * (f7 p : ℤ))) -
        (210 * (((Jb : ℤ) + (if zr then -(2 : ℤ) else (2 : ℤ)) + (p : ℤ)) * (f2 p : ℤ)) +
         105 * (((Jb : ℤ) + (if zr then -(w4 : ℤ) else (w4 : ℤ)) + (p : ℤ)) * (f4 p : ℤ)) +
         70 * (((Jb : ℤ) + (if zr then -(w6 : ℤ) else (w6 : ℤ)) + (p : ℤ)) * (f6 p : ℤ))) := fun p hp => by
      have hp' : p < 4 * 69824 := by have := Finset.mem_range.mp hp; omega
      have h := zex64 (s := 1) (B0 := B0) (by decide) (by decide) hw4 hw5 hw6 hw7 zr p (f2 p) (f3 p) (f4 p) (f5 p) (f6 p) (f7 p)
        (by have := hf_neg p (by omega); omega) (by simpa [Nat.one_mul] using hdw_lo p hp')
      dsimp only [dw, d0, sw, rOf] at h ⊢; simp only [Nat.one_mul, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, one_mul] at h
      push_cast at h ⊢; linarith only [h]
    rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.one_mul, Nat.cast_one, one_mul]; ring

theorem zny64 {Jb B0 ZU Kq Qs QL : ℕ} {idxM : List ℕ}
    (zbN : 1 ≤ Jb) (zbI : 0 < B0) (zbJ : (2 * 69824) * (2 * B0) < 2 ^ 52) (zbH : B0 * (Jb + 4 * 69824) < 2 ^ 60)
    (honesB0 : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) B0) (hmaskN : Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1)
    (hmask2 : Qs = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1)) (hmask104 : QL = Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 69824)) 1)
    (hidxM : idxM = JG 18 52) :
    FF64 Jb (Qf 1 false) (Qg 1 false) (Qh 1 4 false) (Qi 1 5 false) (Qj 1 6 false) (Qk 1 7 false)
      ZU Kq Qs QL idxM false 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      (word (2 ^ 104) 69824 (fun m => ZR B0 1 Jb (4 * m)), word (2 ^ 104) 69824 (fun m => ZR B0 1 Jb (4 * m + 2))) := by
  have JD : (0 : ℕ) = word (2 ^ 52) (2 * 69824 + 8) (fun _ => 0) := by simp [word]
  obtain ⟨pf, hpfW, _, hpfZ⟩ := zeC64 (Jb := Jb) (w4 := 4) (w5 := 5) (w6 := 6) (w7 := 7) (B0 := B0) (Y0 := 0)
    zbN le_rfl le_rfl le_rfl le_rfl (by decide +kernel) false honesB0 hmaskN hmask2 hmask104 hidxM
    (f2 := fun _ => 0) (f3 := fun _ => 0) (f4 := fun _ => 0) (f5 := fun _ => 0) (f6 := fun _ => 0) (f7 := fun _ => 0)
    (fun _ _ => by simpa using zbI) (fun _ _ => by simpa using zbJ) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun p hp => by simp; exact lt_of_le_of_lt (Nat.mul_le_mul_left B0 (Nat.add_le_add_left hp.le Jb)) zbH)
  rw [← JD] at hpfW
  have hpf_eq : ∀ u < 4 * 69824, pf u = ZR B0 1 Jb u := fun u hu => by have hz := hpfZ u hu; simp at hz; exact_mod_cast hz
  rw [hpfW, Prod.mk.injEq]; exact ⟨zT fun m hm => hpf_eq (4 * m) (by omega), zT fun m hm => hpf_eq (4 * m + 2) (by omega)⟩

noncomputable def FG64 (Jb c2 c3 c4 c5 c6 c7 ZU YR JF : ℕ) (Pa : List ℕ) (zr : Bool) (Y0 : ℕ)
    (e2 o2 e3 o3 e4 o4 e5 o5 e6 o6 e7 o7 : ℕ) : ℕ :=
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 e2 e3 e4 e5 e6 e7) fun d0E swE =>
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 o2 o3 o4 o5 o6 o7) fun d0O swO =>
  zb (Nat.land d0E YR) fun dE =>
  zb (Nat.land (Nat.shiftLeft d0O 52) YR) fun dO =>
  zb (Nat.land swE YR) fun sE =>
  zb (Nat.land (Nat.shiftLeft swO 52) YR) fun sO =>
  zb (Nat.add dE dO) fun dSum2 =>
  zb (Nat.add sE sO) fun sSum2 =>
  zb (Nat.land (Nat.add dSum2 (Nat.shiftLeft dSum2 52)) JF) fun dQuad =>
  zb (Nat.land (Nat.add (Nat.add (Nat.mul 2 dSum2) dE) (Nat.shiftLeft dE 52)) JF) fun dOff =>
  zb (Nat.land (Nat.add sSum2 (Nat.shiftLeft sSum2 52)) JF) fun swQuad =>
  zb (Fg 17 Pa dQuad) fun t =>
  zb (Nat.add (Nat.add (Nat.mul dQuad (Nat.sub Jb 3)) dOff) (Nat.mul 4 t)) fun base =>
  zb (if !zr then Nat.sub base swQuad else Nat.add base swQuad) fun qdw =>
  Words.prefixW 104 69824 (Nat.add qdw Y0)

theorem zft64 {M : ℕ} (g : ℕ → ℕ) (hg : ∀ r < 2 * M + 1, g r < 2 ^ 52) :
    Nat.land (word (2 ^ 52) (2 * M + 1) g) (Nat.mul (zm 104 M) (Nat.sub (Nat.shiftLeft 1 52) 1)) =
      word (2 ^ 104) M (fun q => g (2 * q)) := by
  have VP : Nat.mul (zm 104 M) (Nat.sub (Nat.shiftLeft 1 52) 1) = word (2 ^ 104) M (fun _ => 2 ^ 52 - 1) := by
    rw [Zh, ZN, ZP, Nat.one_shiftLeft, QG 104 M (by decide), ZQ]; exact zT fun _ _ => Nat.one_mul _
  have hmask_lt : word (2 ^ 104) M (fun _ => 2 ^ 52 - 1) < 2 ^ (104 * M) := by
    rw [pow_mul]; exact QD (2 ^ 104) M _ (Nat.two_pow_pos 104) (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos 52) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hsplit : word (2 ^ 52) (2 * M + 1) g = word (2 ^ 52) (2 * M) g + 2 ^ (104 * M) * g (2 * M) := by
    rw [Words.split (2 ^ 52) (2 * M) 1, ← pow_mul, show 52 * (2 * M) = 104 * M by ring]
    simp only [word, Finset.sum_range_one, pow_zero, Nat.mul_one, Nat.add_zero]
  have hdrop : (word (2 ^ 52) (2 * M) g + 2 ^ (104 * M) * g (2 * M)) &&& word (2 ^ 104) M (fun _ => 2 ^ 52 - 1) =
      word (2 ^ 52) (2 * M) g &&& word (2 ^ 104) M (fun _ => 2 ^ 52 - 1) := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hj : j < 104 * M
    · have YW : (word (2 ^ 52) (2 * M) g + 2 ^ (104 * M) * g (2 * M)) / 2 ^ j = word (2 ^ 52) (2 * M) g / 2 ^ j + 2 ^ (104 * M - j) * g (2 * M) := by
        have hp : 2 ^ (104 * M) = 2 ^ j * 2 ^ (104 * M - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      have hev : 2 ∣ 2 ^ (104 * M - j) * g (2 * M) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have htb : (word (2 ^ 52) (2 * M) g + 2 ^ (104 * M) * g (2 * M)).testBit j = (word (2 ^ 52) (2 * M) g).testBit j := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, YW, Nat.and_comm 1, Nat.and_one_is_mod]
        obtain ⟨c, hc⟩ := hev; rw [hc, Nat.add_mul_mod_self_left]
      rw [htb]
    · have h0 : (word (2 ^ 104) M (fun _ => 2 ^ 52 - 1)).testBit j = false :=
        Nat.testBit_eq_false_of_lt (hmask_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0, Bool.and_false, Bool.and_false]
  rw [Qy, VP, hsplit, hdrop]
  have h1 := congrArg Prod.fst (ER64 (W := 52) (W2 := 104) (M := M) (by decide) (by decide) rfl g (fun r hr => hg r (by omega)))
  unfold QO at h1; simp only [bindN_eq, Qy, VP] at h1; exact h1

set_option maxHeartbeats 1400000 in
theorem zeD64 {Jb w4 w5 w6 w7 B0 Y0 ZU Kq JF : ℕ} {idxM : List ℕ}
    (zdx : 3 ≤ Jb) (hw4 : 4 ≤ w4) (hw5 : 5 ≤ w5) (hw6 : 6 ≤ w6) (hw7 : 7 ≤ w7)
    (I9 : Y0 < 2 ^ 69) (zr : Bool)
    (honesB0 : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) B0)
    (hmaskN : Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1)
    (hmaskEv : JF = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hidxM : idxM = JG 17 104)
    {f2 f3 f4 f5 f6 f7 : ℕ → ℕ}
    (hf_neg : ∀ p < 4 * 69824 + 16, 210 * f2 p + 105 * f4 p + 70 * f6 p < B0)
    (hf_t : ∀ p < 4 * 69824 + 16, 69824 * (4 * (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p))) < 2 ^ 52)
    (hf_sw : ∀ p < 4 * 69824 + 16, 4 * (Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p) < 2 ^ 52)
    (hdw_lo : ∀ p < 4 * 69824, Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p ≤
      (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (Jb + p))
    (hdw_hi : ∀ p < 4 * 69824, (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (Jb + p) +
      (Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p) < 2 ^ 60) :
    ∃ pf : ℕ → ℕ,
      FG64 Jb (Qf 1 zr) (Qg 1 zr) (Qh 1 w4 zr) (Qi 1 w5 zr) (Qj 1 w6 zr) (Qk 1 w7 zr) ZU Kq JF idxM zr Y0
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f2 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f2 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f3 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f3 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f4 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f4 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f5 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f5 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f6 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f6 (2 * r + 1)))
        (word (2 ^ 52) (2 * 69824 + 8) (fun r => f7 (2 * r))) (word (2 ^ 52) (2 * 69824 + 8) (fun r => f7 (2 * r + 1))) =
        word (2 ^ 104) 69824 (fun q => pf (4 * q)) ∧
      (∀ u < 4 * 69824, pf u < 2 ^ 80) ∧
      (∀ u < 4 * 69824, (pf u : ℤ) = (ZR B0 1 Jb u : ℤ) + (Y0 : ℤ) +
          (140 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then (3 : ℤ) else -(3 : ℤ)) + (p : ℤ)) * (f3 p : ℤ)) +
           84 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then (w5 : ℤ) else -(w5 : ℤ)) + (p : ℤ)) * (f5 p : ℤ)) +
           60 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then (w7 : ℤ) else -(w7 : ℤ)) + (p : ℤ)) * (f7 p : ℤ))) -
          (210 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then -(2 : ℤ) else (2 : ℤ)) + (p : ℤ)) * (f2 p : ℤ)) +
           105 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then -(w4 : ℤ) else (w4 : ℤ)) + (p : ℤ)) * (f4 p : ℤ)) +
           70 * (∑ p ∈ range (u + 1), ((Jb : ℤ) + (if zr then -(w6 : ℤ) else (w6 : ℤ)) + (p : ℤ)) * (f6 p : ℤ)))) := by
  subst honesB0; subst hmaskN; subst hmaskEv; subst hidxM
  let d0 : ℕ → ℕ := fun p => B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)
  let sw : ℕ → ℕ := fun p => Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p + Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p
  let dw : ℕ → ℕ := fun p => if !zr then d0 p * (Jb + p) - sw p else d0 p * (Jb + p) + sw p
  let pf : ℕ → ℕ := fun u => Y0 + ∑ p ∈ range (u + 1), dw p
  let dE : ℕ → ℕ := fun r => d0 (2 * r); let dO : ℕ → ℕ := fun r => if r = 0 then 0 else d0 (2 * r - 1)
  let sE : ℕ → ℕ := fun r => sw (2 * r); let sO : ℕ → ℕ := fun r => if r = 0 then 0 else sw (2 * r - 1)
  let dSum2 : ℕ → ℕ := fun r => dE r + dO r; let sSum2 : ℕ → ℕ := fun r => sE r + sO r
  let dQ : ℕ → ℕ := fun q => if q = 0 then d0 0 else d0 (4 * q - 3) + d0 (4 * q - 2) + d0 (4 * q - 1) + d0 (4 * q)
  let dOff : ℕ → ℕ := fun q => if q = 0 then 3 * d0 0 else 3 * d0 (4 * q) + 2 * d0 (4 * q - 1) + d0 (4 * q - 2)
  let swQ : ℕ → ℕ := fun q => if q = 0 then sw 0 else sw (4 * q - 3) + sw (4 * q - 2) + sw (4 * q - 1) + sw (4 * q)
  let quadDW : ℕ → ℕ := fun q => if q = 0 then dw 0 else dw (4 * q - 3) + dw (4 * q - 2) + dw (4 * q - 1) + dw (4 * q)
  have Kk : ∀ p < 4 * 69824 + 16, 69824 * (4 * d0 p) < 2 ^ 52 := fun p hp => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))) (hf_t p hp)
  have hd0_lt : ∀ p < 4 * 69824 + 16, d0 p < 2 ^ 52 := fun p hp => by have := Kk p hp; omega
  have hsw_lt : ∀ p < 4 * 69824 + 16, sw p < 2 ^ 52 := fun p hp => by have := hf_sw p hp; dsimp only [sw] at *; omega
  have hdw_lt60 : ∀ p < 4 * 69824, dw p < 2 ^ 60 := fun p hp => by have h := hdw_hi p hp; dsimp only [dw, d0, sw] at *; cases zr <;> simp <;> omega
  have hpf_lt80 : ∀ u < 4 * 69824, pf u < 2 ^ 80 := fun u hu => by
    have ZM : ∑ p ∈ range (u + 1), dw p ≤ (u + 1) * 2 ^ 60 := (Finset.sum_le_sum fun p hp => (hdw_lt60 p (by have := Finset.mem_range.mp hp; omega)).le).trans (by simp)
    dsimp only [pf]; exact lt_of_le_of_lt (Nat.add_le_add I9.le (ZM.trans (Nat.mul_le_mul_right _ (by omega : u + 1 ≤ 4 * 69824)))) (by decide +kernel)
  have hdQ_lt : ∀ q < 69824, q * dQ q < 2 ^ 52 ∧ dQ q < 2 ^ 104 := fun q hq => by
    have h1 : 69824 * dQ q < 2 ^ 52 := by
      dsimp only [dQ]; split_ifs with h0
      · have := Kk 0 (by decide); omega
      · have a := Kk (4 * q - 3) (by omega); have b := Kk (4 * q - 2) (by omega); have c := Kk (4 * q - 1) (by omega); have d := Kk (4 * q) (by omega); omega
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : q ≤ 69824)) h1, lt_of_lt_of_le (by omega : dQ q < 2 ^ 52) (Nat.pow_le_pow_right (by decide) (by decide))⟩
  have hquad_base : ∀ q < 69824, dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q) =
      if q = 0 then d0 0 * Jb else d0 (4 * q - 3) * (Jb + (4 * q - 3)) + d0 (4 * q - 2) * (Jb + (4 * q - 2)) + d0 (4 * q - 1) * (Jb + (4 * q - 1)) + d0 (4 * q) * (Jb + 4 * q) := fun q hq => by
    by_cases h0 : q = 0
    · subst h0; dsimp only [dQ, dOff]; simp only [↓reduceIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]; zify [zdx]; ring
    · dsimp only [dQ, dOff]; simp only [if_neg h0]; zify [zdx, show 3 ≤ 4 * q by omega, show 2 ≤ 4 * q by omega, show 1 ≤ 4 * q by omega]; ring
  have hquad_le : ∀ q < 69824, swQ q ≤ dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q) := fun q hq => by
    rw [hquad_base q hq]; by_cases h0 : q = 0
    · subst h0; dsimp only [swQ]; simp only [↓reduceIte]; have := hdw_lo 0 (by decide); dsimp only [d0, sw] at *; omega
    · dsimp only [swQ]; simp only [if_neg h0]
      have h1 := hdw_lo (4 * q - 3) (by omega); have h2 := hdw_lo (4 * q - 2) (by omega); have h3 := hdw_lo (4 * q - 1) (by omega); have h4 := hdw_lo (4 * q) (by omega)
      dsimp only [d0, sw] at *; omega
  have hquad_eq : ∀ q < 69824, (if !zr then (dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q)) - swQ q else (dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q)) + swQ q) = quadDW q := fun q hq => by
    rw [hquad_base q hq]; by_cases h0 : q = 0
    · subst h0; dsimp only [quadDW, swQ, dw]; simp
    · dsimp only [quadDW, swQ, dw]; simp only [if_neg h0]
      have h1 := hdw_lo (4 * q - 3) (by omega); have h2 := hdw_lo (4 * q - 2) (by omega); have h3 := hdw_lo (4 * q - 1) (by omega); have h4 := hdw_lo (4 * q) (by omega)
      dsimp only [d0, sw] at *; cases zr <;> simp <;> omega
  have hsum_quad : ∀ q, ∑ t ∈ range (q + 1), quadDW t = ∑ p ∈ range (4 * q + 1), dw p := by
    intro q; induction q with
    | zero => simp [quadDW]
    | succ q ih =>
      rw [Finset.sum_range_succ, ih]; conv_rhs => rw [show 4 * (q + 1) + 1 = (4 * q + 1) + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [quadDW]; rw [if_neg (by omega), show 4 * (q + 1) - 3 = 4 * q + 1 by omega, show 4 * (q + 1) - 2 = 4 * q + 1 + 1 by omega, show 4 * (q + 1) - 1 = 4 * q + 1 + 1 + 1 by omega, show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by omega]; ring
  have hmask_tr (g : ℕ → ℕ) (hg : ∀ r < 2 * 69824 + 8, g r < 2 ^ 52) :
      Nat.land (word (2 ^ 52) (2 * 69824 + 8) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1) = word (2 ^ 52) (2 * 69824) g := by
    rw [K5 g hg]; exact zT fun r hr => by rw [if_pos (by omega)]
  have hmask_shl (g : ℕ → ℕ) (hg : ∀ r < 2 * 69824 + 8, g r < 2 ^ 52) :
      Nat.land (Nat.shiftLeft (word (2 ^ 52) (2 * 69824 + 8) g) 52) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1) = word (2 ^ 52) (2 * 69824) (fun r => if r = 0 then 0 else g (r - 1)) := by
    have hsh1 : Nat.shiftLeft (word (2 ^ 52) (2 * 69824 + 8) g) 52 = word (2 ^ 52) (1 + (2 * 69824 + 8)) (fun r => if r < 1 then 0 else g (r - 1)) := by
      simpa only [Zh, Nat.mul_one] using Ft (w := 52) (L := 2 * 69824 + 8) (k := 1) g
    rw [hsh1, K5 _ (fun r hr => by split_ifs with h; exact Nat.two_pow_pos 52; exact hg (r - 1) (by omega))]
    exact zT fun r hr => by by_cases h0 : r = 0; subst h0; simp; rw [if_pos (by omega), if_neg (by omega), if_neg h0]
  have hshl1_add (g h : ℕ → ℕ) :
      Nat.add (word (2 ^ 52) (2 * 69824) g) (Nat.shiftLeft (word (2 ^ 52) (2 * 69824) h) 52) =
        word (2 ^ 52) (2 * 69824 + 1) (fun r => (if r < 2 * 69824 then g r else 0) + (if r = 0 then 0 else h (r - 1))) := by
    have hsh1 : Nat.shiftLeft (word (2 ^ 52) (2 * 69824) h) 52 = word (2 ^ 52) (2 * 69824 + 1) (fun r => if r = 0 then 0 else h (r - 1)) := by
      rw [show 2 * 69824 + 1 = 1 + 2 * 69824 by omega]
      simpa only [Zh, Nat.mul_one, show ∀ r, (r < 1) ↔ (r = 0) by intro r; omega] using Ft (w := 52) (L := 2 * 69824) (k := 1) h
    rw [Zg, hsh1, Z9 (by decide : 2 * 69824 ≤ 2 * 69824 + 1), Z2]
  refine ⟨pf, ?_, hpf_lt80, ?_⟩
  · unfold FG64; simp only [Kg, bindN_eq]
    rw [za7_64 (by decide) _ _ _ _ _ _ (fun r hr => by have := hf_neg (2 * r) (by omega); omega),
        za7_64 (by decide) _ _ _ _ _ _ (fun r hr => by have := hf_neg (2 * r + 1) (by omega); omega)]
    dsimp only
    rw [hmask_tr _ (fun r hr => hd0_lt (2 * r) (by omega)), hmask_shl _ (fun r hr => hd0_lt (2 * r + 1) (by omega)),
        hmask_tr _ (fun r hr => hsw_lt (2 * r) (by omega)), hmask_shl _ (fun r hr => hsw_lt (2 * r + 1) (by omega))]
    have hdO_c : (fun r => if r = 0 then 0 else d0 (2 * (r - 1) + 1)) = dO := funext fun r => by dsimp only [dO]; split_ifs; rfl; exact congrArg d0 (by omega)
    have hsO_c : (fun r => if r = 0 then 0 else sw (2 * (r - 1) + 1)) = sO := funext fun r => by dsimp only [sO]; split_ifs; rfl; exact congrArg sw (by omega)
    have hwdSum : Nat.add (word (2 ^ 52) (2 * 69824) (fun r => d0 (2 * r))) (word (2 ^ 52) (2 * 69824) dO) = word (2 ^ 52) (2 * 69824) dSum2 := by rw [Zg, Z2]
    have hwsSum : Nat.add (word (2 ^ 52) (2 * 69824) (fun r => sw (2 * r))) (word (2 ^ 52) (2 * 69824) sO) = word (2 ^ 52) (2 * 69824) sSum2 := by rw [Zg, Z2]
    have hwdE : word (2 ^ 52) (2 * 69824) (fun r => d0 (2 * r)) = word (2 ^ 52) (2 * 69824) dE := rfl
    rw [hdO_c, hsO_c, hwdSum, hwsSum, hwdE]
    have hdQuadW : Nat.land (Nat.add (word (2 ^ 52) (2 * 69824) dSum2) (Nat.shiftLeft (word (2 ^ 52) (2 * 69824) dSum2) 52))
        (Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1)) = word (2 ^ 104) 69824 dQ := by
      rw [hshl1_add, zft64 _ (fun r hr => by
        dsimp only [dSum2, dE, dO]
        have h1 : (if r < 2 * 69824 then d0 (2 * r) + (if r = 0 then 0 else d0 (2 * r - 1)) else 0) < 2 ^ 51 := by
          split_ifs with h1 h2; · have := Kk (2 * r) (by omega); omega
          · have := Kk (2 * r) (by omega); have := Kk (2 * r - 1) (by omega); omega
          · decide
        have h2 : (if r = 0 then 0 else d0 (2 * (r - 1)) + (if r - 1 = 0 then 0 else d0 (2 * (r - 1) - 1))) < 2 ^ 51 := by
          split_ifs with h1 h2; · decide
          · have := Kk (2 * (r - 1)) (by omega); omega
          · have := Kk (2 * (r - 1)) (by omega); have := Kk (2 * (r - 1) - 1) (by omega); omega
        omega)]
      refine zT (b := 2 ^ 104) (n := 69824) fun q hq => ?_
      by_cases h0 : q = 0; · subst h0; simp [dQ, dSum2, dE, dO]
      · dsimp only [dQ, dSum2, dE, dO]; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h0]
        rw [show 2 * (2 * q) = 4 * q by omega, show 2 * (2 * q - 1) = 4 * q - 2 by omega, show 4 * q - 2 - 1 = 4 * q - 3 by omega]; ring
    have hdOffW : Nat.land (Nat.add (Nat.add (Nat.mul 2 (word (2 ^ 52) (2 * 69824) dSum2)) (word (2 ^ 52) (2 * 69824) dE))
        (Nat.shiftLeft (word (2 ^ 52) (2 * 69824) dE) 52)) (Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1)) = word (2 ^ 104) 69824 dOff := by
      have h2s : Nat.add (Nat.mul 2 (word (2 ^ 52) (2 * 69824) dSum2)) (word (2 ^ 52) (2 * 69824) dE) = word (2 ^ 52) (2 * 69824) (fun r => 2 * dSum2 r + dE r) := by
        rw [Zg, Zh, Nat.mul_comm 2, ZQ, Z2]; exact zT fun r _ => by ring
      rw [h2s, hshl1_add, zft64 _ (fun r hr => by
        dsimp only [dSum2, dE, dO]
        have h1 : (if r < 2 * 69824 then 2 * (d0 (2 * r) + if r = 0 then 0 else d0 (2 * r - 1)) + d0 (2 * r) else 0) < 2 ^ 51 := by
          split_ifs with h1 h2; · have := Kk (2 * r) (by omega); omega
          · have := Kk (2 * r) (by omega); have := Kk (2 * r - 1) (by omega); omega
          · decide
        have h2 : (if r = 0 then 0 else d0 (2 * (r - 1))) < 2 ^ 51 := by split_ifs with h1; decide; have := Kk (2 * (r - 1)) (by omega); omega
        omega)]
      refine zT (b := 2 ^ 104) (n := 69824) fun q hq => ?_
      by_cases h0 : q = 0; · subst h0; simp [dOff, dSum2, dE, dO]; ring
      · dsimp only [dOff, dSum2, dE, dO]; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg h0]
        rw [show 2 * (2 * q) = 4 * q by omega, show 2 * (2 * q - 1) = 4 * q - 2 by omega]; ring
    have hswQuadW : Nat.land (Nat.add (word (2 ^ 52) (2 * 69824) sSum2) (Nat.shiftLeft (word (2 ^ 52) (2 * 69824) sSum2) 52))
        (Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1)) = word (2 ^ 104) 69824 swQ := by
      rw [hshl1_add, zft64 _ (fun r hr => by
        dsimp only [sSum2, sE, sO]
        have h1 : (if r < 2 * 69824 then sw (2 * r) + (if r = 0 then 0 else sw (2 * r - 1)) else 0) < 2 ^ 51 := by
          split_ifs with h1 h2; · have := hf_sw (2 * r) (by omega); dsimp only [sw] at *; omega
          · have := hf_sw (2 * r) (by omega); have := hf_sw (2 * r - 1) (by omega); dsimp only [sw] at *; omega
          · decide
        have h2 : (if r = 0 then 0 else sw (2 * (r - 1)) + (if r - 1 = 0 then 0 else sw (2 * (r - 1) - 1))) < 2 ^ 51 := by
          split_ifs with h1 h2; · decide
          · have := hf_sw (2 * (r - 1)) (by omega); dsimp only [sw] at *; omega
          · have := hf_sw (2 * (r - 1)) (by omega); have := hf_sw (2 * (r - 1) - 1) (by omega); dsimp only [sw] at *; omega
        omega)]
      refine zT (b := 2 ^ 104) (n := 69824) fun q hq => ?_
      by_cases h0 : q = 0; · subst h0; simp [swQ, sSum2, sE, sO]
      · dsimp only [swQ, sSum2, sE, sO]; rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h0]
        rw [show 2 * (2 * q) = 4 * q by omega, show 2 * (2 * q - 1) = 4 * q - 2 by omega, show 4 * q - 2 - 1 = 4 * q - 3 by omega]; ring
    have hmulIdx : Fg 17 (JG 17 104) (word (2 ^ 104) 69824 dQ) = word (2 ^ 104) 69824 (fun q => q * dQ q) := by
      rw [Z9 (by decide : 69824 ≤ 2 ^ 17), zfF (by decide) _ (fun q _ => by split_ifs with h; exact (hdQ_lt q h).2; exact Nat.two_pow_pos _)]
      have hc : word (2 ^ 104) (2 ^ 17) (fun q => q * (if q < 69824 then dQ q else 0)) = word (2 ^ 104) (2 ^ 17) (fun q => if q < 69824 then q * dQ q else 0) := zT fun q _ => by split_ifs <;> simp
      rw [hc, ← Z9 (by decide : 69824 ≤ 2 ^ 17)]
    rw [hdQuadW, hdOffW, hswQuadW, hmulIdx]
    have hbaseW : Nat.add (Nat.add (Nat.mul (word (2 ^ 104) 69824 dQ) (Nat.sub Jb 3)) (word (2 ^ 104) 69824 dOff))
        (Nat.mul 4 (word (2 ^ 104) 69824 (fun q => q * dQ q))) = word (2 ^ 104) 69824 (fun q => dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q)) := by
      simp only [Zg, Zh, ZN, ZQ, Z2]; rw [Nat.mul_comm 4, ZQ, Z2]; exact zT fun q _ => by ring
    rw [hbaseW]
    have hqdwW : (if !zr then Nat.sub (word (2 ^ 104) 69824 (fun q => dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q))) (word (2 ^ 104) 69824 swQ)
        else Nat.add (word (2 ^ 104) 69824 (fun q => dQ q * (Jb - 3) + dOff q + 4 * (q * dQ q))) (word (2 ^ 104) 69824 swQ)) = word (2 ^ 104) 69824 quadDW := by
      cases zr
      · simp only [Bool.not_false, ↓reduceIte, ZN]; rw [J4 _ _ _ _ hquad_le]; exact zT fun q hq => by simpa only [Bool.not_false, ↓reduceIte] using hquad_eq q hq
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Zg, Z2]; exact zT fun q hq => by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hquad_eq q hq
    rw [hqdwW, zcJ (by decide : 1 ≤ 69824)]
    have hsum_b : ∀ q < 69824, ∑ t ∈ range (q + 1), (if t = 0 then quadDW 0 + Y0 else quadDW t) = pf (4 * q) := by
      intro q hq; rw [show q + 1 = 1 + q by omega, Finset.sum_range_add, Finset.sum_range_one, if_pos rfl]
      have hrest : ∑ x ∈ range q, (if 1 + x = 0 then quadDW 0 + Y0 else quadDW (1 + x)) = ∑ x ∈ range q, quadDW (1 + x) := Finset.sum_congr rfl fun x _ => by rw [if_neg (by omega)]
      rw [hrest]; have hfull := hsum_quad q; rw [show q + 1 = 1 + q by omega, Finset.sum_range_add, Finset.sum_range_one] at hfull
      dsimp only [pf]; rw [← hfull]; ring
    have Fd : ∑ t ∈ range 69824, (if t = 0 then quadDW 0 + Y0 else quadDW t) < 2 ^ 104 - 1 := by
      rw [show (69824 : ℕ) = 69823 + 1 by decide, hsum_b 69823 (by decide)]
      exact lt_trans (hpf_lt80 (4 * 69823) (by decide)) (by decide +kernel)
    rw [zaZ (by decide) _ Fd]; exact zT fun q hq => hsum_b q hq
  · intro u hu; dsimp only [pf, ZR]; push_cast
    have hterm : ∀ p ∈ range (u + 1), (dw p : ℤ) =
        (B0 : ℤ) * ((Jb : ℤ) + (p : ℤ)) +
        (140 * (((Jb : ℤ) + (if zr then (3 : ℤ) else -(3 : ℤ)) + (p : ℤ)) * (f3 p : ℤ)) +
         84 * (((Jb : ℤ) + (if zr then (w5 : ℤ) else -(w5 : ℤ)) + (p : ℤ)) * (f5 p : ℤ)) +
         60 * (((Jb : ℤ) + (if zr then (w7 : ℤ) else -(w7 : ℤ)) + (p : ℤ)) * (f7 p : ℤ))) -
        (210 * (((Jb : ℤ) + (if zr then -(2 : ℤ) else (2 : ℤ)) + (p : ℤ)) * (f2 p : ℤ)) +
         105 * (((Jb : ℤ) + (if zr then -(w4 : ℤ) else (w4 : ℤ)) + (p : ℤ)) * (f4 p : ℤ)) +
         70 * (((Jb : ℤ) + (if zr then -(w6 : ℤ) else (w6 : ℤ)) + (p : ℤ)) * (f6 p : ℤ))) := fun p hp => by
      have hp' : p < 4 * 69824 := by have := Finset.mem_range.mp hp; omega
      have h := zex64 (s := 1) (B0 := B0) (by decide) (by decide) hw4 hw5 hw6 hw7 zr p (f2 p) (f3 p) (f4 p) (f5 p) (f6 p) (f7 p)
        (by have := hf_neg p (by omega); omega) (by simpa [Nat.one_mul] using hdw_lo p hp')
      dsimp only [dw, d0, sw, rOf] at h ⊢; simp only [Nat.one_mul, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, one_mul] at h
      push_cast at h ⊢; linarith only [h]
    rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.one_mul, Nat.cast_one, one_mul]; ring

theorem znz64 {Jb B0 ZU Kq JF : ℕ} {idxM : List ℕ}
    (zdx : 3 ≤ Jb) (zbI : 0 < B0) (zbJ : 69824 * (4 * B0) < 2 ^ 52) (zbH : B0 * (Jb + 4 * 69824) < 2 ^ 60)
    (honesB0 : ZU = Nat.mul (zm 52 (2 * 69824 + 8)) B0) (hmaskN : Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2 * 69824))) 1)
    (hmaskEv : JF = Nat.mul (zm 104 69824) (Nat.sub (Nat.shiftLeft 1 52) 1)) (hidxM : idxM = JG 17 104) :
    FG64 Jb (Qf 1 false) (Qg 1 false) (Qh 1 4 false) (Qi 1 5 false) (Qj 1 6 false) (Qk 1 7 false)
      ZU Kq JF idxM false 0 0 0 0 0 0 0 0 0 0 0 0 0 = word (2 ^ 104) 69824 (fun q => ZR B0 1 Jb (4 * q)) := by
  have JD : (0 : ℕ) = word (2 ^ 52) (2 * 69824 + 8) (fun _ => 0) := by simp [word]
  obtain ⟨pf, hpfW, _, hpfZ⟩ := zeD64 (Jb := Jb) (w4 := 4) (w5 := 5) (w6 := 6) (w7 := 7) (B0 := B0) (Y0 := 0)
    zdx le_rfl le_rfl le_rfl le_rfl (by decide +kernel) false honesB0 hmaskN hmaskEv hidxM
    (f2 := fun _ => 0) (f3 := fun _ => 0) (f4 := fun _ => 0) (f5 := fun _ => 0) (f6 := fun _ => 0) (f7 := fun _ => 0)
    (fun _ _ => by simpa using zbI) (fun _ _ => by simpa using zbJ) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun p hp => by simp; exact lt_of_le_of_lt (Nat.mul_le_mul_left B0 (Nat.add_le_add_left hp.le Jb)) zbH)
  rw [← JD] at hpfW
  have hpf_eq : ∀ u < 4 * 69824, pf u = ZR B0 1 Jb u := fun u hu => by have hz := hpfZ u hu; simp at hz; exact_mod_cast hz
  rw [hpfW]; exact zT (b := 2 ^ 104) (n := 69824) fun q hq => hpf_eq (4 * q) (by omega)


-- ============================================================
-- 7. Upper-bound numeric guards zgR64, zdh64, zbe64, zaY_hi
-- ============================================================
set_option maxHeartbeats 1600000 in
theorem zgR64 {s M4 B0 w4 w5 w6 w7 : ℕ} (zr : Bool)
    {f2 f3 f4 f5 f6 f7 : ℕ → ℕ}
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hB0 : B0 = if s = 2 then VG else if s = 3 then Vb else Ke)
    (hM4 : M4 = if s = 2 then 34912 else if s = 3 then 23275 else 17456)
    (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12) (hw6 : w6 = 12) (hw7 : w7 = 16)
    (h2 : ∀ p < 4 * M4 + 16, f2 p ≤ Y2_64 s 2)
    (h3 : ∀ p < 4 * M4 + 16, f3 p ≤ Y2_64 s 3)
    (h4 : ∀ p < 4 * M4 + 16, f4 p ≤ 3 * Y2_64 s 4)
    (h5 : ∀ p < 4 * M4 + 16, f5 p ≤ 8 * Y2_64 s 5)
    (h6 : ∀ p < 4 * M4 + 16, f6 p ≤ 7 * Y2_64 s 6)
    (h7 : ∀ p < 4 * M4 + 16, f7 p ≤ 10 * Y2_64 s 7) :
    (∀ p < 4 * M4 + 16, 210 * f2 p + 105 * f4 p + 70 * f6 p < B0) ∧
    (∀ p < 4 * M4 + 16, (2 * M4) * (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p)) < 2 ^ (2 * zV s)) ∧
    (∀ p < 4 * M4 + 16,
      Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p +
      Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p < 2 ^ (2 * zV s)) ∧
    (∀ p < 4 * M4,
      Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p +
      Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p ≤
      (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (J0_64 + s * p)) ∧
    (∀ p < 4 * M4,
      (B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (J0_64 + s * p) +
      (Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p +
       Qi s w5 zr * f5 p + Qj s w6 zr * f6 p + Qk s w7 zr * f7 p) < 2 ^ 60) := by
  subst hw6; subst hw7
  let swp : ℕ → ℕ := fun p => Qf s zr * f2 p + Qg s zr * f3 p + Qh s w4 zr * f4 p +
    Qi s w5 zr * f5 p + Qj s 12 zr * f6 p + Qk s 16 zr * f7 p
  let d0p : ℕ → ℕ := fun p => B0 + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)
  have hc4 : Qh s w4 zr ≤ 105 * (6 * 4 + 3) := by
    interval_cases s <;> cases zr <;> simp only [Qh, rOf, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hc5 : Qi s w5 zr ≤ 84 * (12 * 4 + 3) := by
    interval_cases s <;> cases zr <;> simp only [Qi, rOf, ↓reduceIte, Bool.false_eq_true] <;> omega
  have zpm : ∀ p < 4 * M4, 1086720 ≤ J0_64 + s * p := fun p _ => by
    dsimp only [J0_64]; omega
  have zpn : ∀ p < 4 * M4, J0_64 + s * p ≤ 1400000 := fun p hp => by
    interval_cases s <;> (simp only [↓reduceIte, show ¬ (3 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide] at hM4; subst hM4; dsimp only [J0_64]; omega)
  have hsw_le : ∀ p < 4 * M4 + 16, swp p ≤ 2 * 10 ^ 12 := fun p hp => by
    have := h2 p hp; have := h3 p hp; have := h4 p hp; have := h5 p hp; have := h6 p hp; have := h7 p hp
    have h4m := Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m := Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    dsimp only [swp]
    interval_cases s <;> cases zr <;> (simp [Qf, Qg, Qj, Qk, rOf, Y2_64] at * <;> omega)
  have hd0_bd : ∀ p < 4 * M4 + 16, 10 ^ 9 ≤ d0p p ∧ d0p p ≤ 70000000000 := fun p hp => by
    have := h2 p hp; have := h3 p hp; have := h4 p hp; have := h5 p hp; have := h6 p hp; have := h7 p hp
    dsimp only [d0p]
    interval_cases s <;> (simp only [↓reduceIte, show ¬ (3 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide] at hB0; subst hB0; simp [Y2_64, VG, Vb, Ke] at *; omega)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := h2 p hp; have := h4 p hp; have := h6 p hp
    interval_cases s <;> (simp only [↓reduceIte, show ¬ (3 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide] at hB0; subst hB0; simp [Y2_64, VG, Vb, Ke] at *; omega)
  · have := h3 p hp; have := h5 p hp; have := h7 p hp
    interval_cases s <;> (simp only [↓reduceIte, show ¬ (3 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide] at hB0 hM4; subst hB0; subst hM4; simp [Y2_64, VG, Vb, Ke, zV] at *; omega)
  · have hsw := hsw_le p hp
    have h2W : 2 * 10 ^ 12 < 2 ^ (2 * zV s) := by interval_cases s <;> decide +kernel
    exact lt_of_le_of_lt hsw h2W
  · exact le_trans (hsw_le p (by omega)) (le_trans (by decide) (Nat.mul_le_mul (hd0_bd p (by omega)).1 (zpm p hp)))
  · exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (hd0_bd p (by omega)).2 (zpn p hp)) (hsw_le p (by omega))) (by decide +kernel)

theorem zdh64 {w4 w5 w6 w7 : ℕ} (zr : Bool)
    {f2 f3 f4 f5 f6 f7 : ℕ → ℕ}
    (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12) (hw6 : w6 = 12) (hw7 : w7 = 16)
    (h2 : ∀ p < 4 * 69824 + 16, f2 p ≤ Y2_64 1 2)
    (h3 : ∀ p < 4 * 69824 + 16, f3 p ≤ Y2_64 1 3)
    (h4 : ∀ p < 4 * 69824 + 16, f4 p ≤ 3 * Y2_64 1 4)
    (h5 : ∀ p < 4 * 69824 + 16, f5 p ≤ 8 * Y2_64 1 5)
    (h6 : ∀ p < 4 * 69824 + 16, f6 p ≤ 7 * Y2_64 1 6)
    (h7 : ∀ p < 4 * 69824 + 16, f7 p ≤ 10 * Y2_64 1 7) :
    (∀ p < 4 * 69824 + 16, 210 * f2 p + 105 * f4 p + 70 * f6 p < Ql) ∧
    (∀ p < 4 * 69824 + 16, (2 * 69824) * (2 * (Ql + (140 * f3 p + 84 * f5 p + 60 * f7 p))) < 2 ^ 52) ∧
    (∀ p < 4 * 69824 + 16, 69824 * (4 * (Ql + (140 * f3 p + 84 * f5 p + 60 * f7 p))) < 2 ^ 52) ∧
    (∀ p < 4 * 69824 + 16,
      4 * (Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p +
           Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p) < 2 ^ 52) ∧
    (∀ p < 4 * 69824,
      Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p +
      Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p ≤
      (Ql + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (J0_64 + p)) ∧
    (∀ p < 4 * 69824,
      (Ql + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p)) * (J0_64 + p) +
      (Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p +
       Qi 1 w5 zr * f5 p + Qj 1 w6 zr * f6 p + Qk 1 w7 zr * f7 p) < 2 ^ 60) := by
  subst hw6; subst hw7
  have hc4 : Qh 1 w4 zr ≤ 630 := by cases zr <;> simp only [Qh, rOf, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hc5 : Qi 1 w5 zr ≤ 1008 := by cases zr <;> simp only [Qi, rOf, ↓reduceIte, Bool.false_eq_true] <;> omega
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := h2 p hp; have := h4 p hp; have := h6 p hp; simp only [Y2_64, Ql] at *; omega
  · have := h3 p hp; have := h5 p hp; have := h7 p hp; simp only [Y2_64, Ql] at *; omega
  · have := h3 p hp; have := h5 p hp; have := h7 p hp; simp only [Y2_64, Ql] at *; omega
  · have := h2 p hp; have := h3 p hp; have := h4 p hp; have := h5 p hp; have := h6 p hp; have := h7 p hp
    have h4m := Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m := Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    cases zr <;> (simp only [Qf, Qg, Qj, Qk, rOf, Y2_64, ↓reduceIte, Bool.false_eq_true] at * <;> omega)
  · have := h2 p (by omega); have := h3 p (by omega); have := h4 p (by omega)
    have := h5 p (by omega); have := h6 p (by omega); have := h7 p (by omega)
    have h4m := Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m := Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    have hsw_le : Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p +
        Qi 1 w5 zr * f5 p + Qj 1 12 zr * f6 p + Qk 1 16 zr * f7 p ≤ 10 ^ 11 := by
      cases zr <;> (simp only [Qf, Qg, Qj, Qk, rOf, Y2_64, ↓reduceIte, Bool.false_eq_true] at * <;> omega)
    have hd0_ge : 10 ^ 9 ≤ Ql + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p) := by simp only [Y2_64, Ql] at *; omega
    have zpk : 1086720 ≤ J0_64 + p := by dsimp only [J0_64]; omega
    exact le_trans hsw_le (le_trans (by decide) (Nat.mul_le_mul hd0_ge zpk))
  · have := h2 p (by omega); have := h3 p (by omega); have := h4 p (by omega)
    have := h5 p (by omega); have := h6 p (by omega); have := h7 p (by omega)
    have h4m := Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m := Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    have hsw_le : Qf 1 zr * f2 p + Qg 1 zr * f3 p + Qh 1 w4 zr * f4 p +
        Qi 1 w5 zr * f5 p + Qj 1 12 zr * f6 p + Qk 1 16 zr * f7 p ≤ 10 ^ 11 := by
      cases zr <;> (simp only [Qf, Qg, Qj, Qk, rOf, Y2_64, ↓reduceIte, Bool.false_eq_true] at * <;> omega)
    have hd0_le : Ql + (140 * f3 p + 84 * f5 p + 60 * f7 p) - (210 * f2 p + 105 * f4 p + 70 * f6 p) ≤ 20000000000 := by simp only [Y2_64, Ql] at *; omega
    have zpl : J0_64 + p ≤ 1400000 := by dsimp only [J0_64]; omega
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hd0_le zpl) hsw_le) (by decide +kernel)

theorem zbe64 {s k w : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hw : w ≤ 16) :
    (k % 2 = 1 → (K4_64 s k w true : ℤ) = (J0_64 : ℤ) - (rOf s k : ℤ) + (w * s : ℤ)) ∧
    (k % 2 = 0 → (K4_64 s k w true : ℤ) = (J0_64 : ℤ) - (rOf s k : ℤ) - (w * s : ℤ)) := by
  have hdiv_shift : ∀ (A : ℕ), w * s ≤ A → (A - w * s) / s = A / s - w := fun A hle => by
    have h1 : A = (A - w * s) + w * s := by omega
    conv_rhs => rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < s), Nat.add_sub_cancel]
  interval_cases s <;> interval_cases k <;>
    (constructor <;> intro hpar <;> try (exfalso; omega))
  all_goals
    unfold K4_64 Y9 zx64 Zn64 Zl rOf
    simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      show ¬ (2 : ℕ) = 7 by decide, show ¬ (3 : ℕ) = 7 by decide, show ¬ (4 : ℕ) = 7 by decide,
      show ¬ (5 : ℕ) = 7 by decide, show ¬ (6 : ℕ) = 7 by decide,
      show (2 : ℕ) % 2 = 0 by decide, show (3 : ℕ) % 2 = 1 by decide, show (4 : ℕ) % 2 = 0 by decide,
      show (5 : ℕ) % 2 = 1 by decide, show (6 : ℕ) % 2 = 0 by decide, show (7 : ℕ) % 2 = 1 by decide,
      Nat.zero_ne_one, origin, J0_64]
    first
    | (rw [Nat.sub_add_eq, hdiv_shift _ (by omega)]; omega)
    | omega

theorem zaY_hi {q s a M4 B0 w4 w5 w6 w7 L4f L5f L6f L7f : ℕ}
    {f4 : zf B 4 → ℕ} {f5 : zf B 5 → ℕ} {f6 : zf B 6 → ℕ} {f7 : zf B 7 → ℕ}
    {Y0 : ℕ} {pf : ℕ → ℕ}
    (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (YW : s ∣ zw)
    (hw4 : w4 ≤ 16) (hw5 : w5 ≤ 16) (hw6 : w6 ≤ 16) (hw7 : w7 ≤ 16)
    (hsh7_le : s * Zn64 s w7 true ≤ Y9 s 7 w7 true)
    (hbaseZ : (Y0 : ℤ) = (Yc : ℤ) +
      (420 * ((origin * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) +
               s * (∑ i ∈ range (zo64 s 1), i * count q B (zc s) 1 a i)) +
              s * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) : ℕ) +
       140 * (∑ i ∈ range (zx64 s 3 3 true), (Y9 s 3 3 true + s * i) * zi q B (Yb s 3) a i : ℕ) +
       84 * (∑ i ∈ range (zx64 s 5 w5 true), (Y9 s 5 w5 true + s * i) * zi q B f5 a i : ℕ)) -
      (210 * (∑ i ∈ range (zx64 s 2 2 true), (Y9 s 2 2 false + s * i) * zi q B (Yb s 2) a i : ℕ) +
       105 * (∑ i ∈ range (zx64 s 4 w4 true), (Y9 s 4 w4 false + s * i) * zi q B f4 a i : ℕ) +
       70 * (∑ i ∈ range (zx64 s 6 w6 true), (Y9 s 6 w6 false + s * i) * zi q B f6 a i : ℕ)))
    (hpfZ : ∀ u < 4 * M4,
      (pf u : ℤ) = (ZR B0 s J0_64 u : ℤ) + (Y0 : ℤ) +
        (140 * (∑ p ∈ range (u + 1), ((J0_64 : ℤ) - (rOf s 3 : ℤ) + (3 * s : ℤ) + (s * p : ℤ)) *
          (if zx64 s 3 3 true + p < zp64 s 3 then zi q B (Yb s 3) a (zx64 s 3 3 true + p) else 0 : ℕ)) +
         84 * (∑ p ∈ range (u + 1), ((J0_64 : ℤ) - (rOf s 5 : ℤ) + (w5 * s : ℤ) + (s * p : ℤ)) *
          (if zx64 s 5 w5 true + p < L5f then zi q B f5 a (zx64 s 5 w5 true + p) else 0 : ℕ)) +
         60 * (∑ p ∈ range (u + 1), ((J0_64 : ℤ) - (rOf s 7 : ℤ) + (w7 * s : ℤ) + (s * p : ℤ)) *
          (if Zn64 s w7 true ≤ p ∧ p - Zn64 s w7 true < L7f then zi q B f7 a (p - Zn64 s w7 true) else 0 : ℕ))) -
        (210 * (∑ p ∈ range (u + 1), ((J0_64 : ℤ) - (rOf s 2 : ℤ) + -(2 * s : ℤ) + (s * p : ℤ)) *
          (if zx64 s 2 2 true + p < zp64 s 2 then zi q B (Yb s 2) a (zx64 s 2 2 true + p) else 0 : ℕ)) +
         105 * (∑ p ∈ range (u + 1), ((J0_64 : ℤ) - (rOf s 4 : ℤ) + -(w4 * s : ℤ) + (s * p : ℤ)) *
          (if zx64 s 4 w4 true + p < L4f then zi q B f4 a (zx64 s 4 w4 true + p) else 0 : ℕ)) +
         70 * (∑ p ∈ range (u + 1), ((J0_64 : ℤ) - (rOf s 6 : ℤ) + -(w6 * s : ℤ) + (s * p : ℤ)) *
          (if zx64 s 6 w6 true + p < L6f then zi q B f6 a (zx64 s 6 w6 true + p) else 0 : ℕ))))
    {u j : ℕ} (hu : u < 4 * M4) (hj : J0_64 ≤ j)
    (hk2 : Zl s 2 2 false ≤ j ∧ (j - Zl s 2 2 false) / s = zx64 s 2 2 true + u ∧ zx64 s 2 2 true + u < zp64 s 2)
    (hk3 : Zl s 3 3 true ≤ j ∧ (j - Zl s 3 3 true) / s = zx64 s 3 3 true + u ∧ zx64 s 3 3 true + u < zp64 s 3)
    (hk4 : Zl s 4 w4 false ≤ j ∧ (j - Zl s 4 w4 false) / s = zx64 s 4 w4 true + u ∧ zx64 s 4 w4 true + u < L4f)
    (hk5 : Zl s 5 w5 true ≤ j ∧ (j - Zl s 5 w5 true) / s = zx64 s 5 w5 true + u ∧ zx64 s 5 w5 true + u < L5f)
    (hk6 : Zl s 6 w6 false ≤ j ∧ (j - Zl s 6 w6 false) / s = zx64 s 6 w6 true + u ∧ zx64 s 6 w6 true + u < L6f)
    (h7lt : j < Zl s 7 w7 true → u < Zn64 s w7 true)
    (h7ge : Zl s 7 w7 true ≤ j → Zn64 s w7 true ≤ u ∧ (j - Zl s 7 w7 true) / s = u - Zn64 s w7 true ∧ u - Zn64 s w7 true < L7f) :
    (pf u : ℤ) = (ZR B0 s J0_64 u : ℤ) + (Yc : ℤ) +
      (VX s q w4 w5 w6 w7 f4 f5 f6 f7 a j).hi := by
  have hk1 := znA64_hi (q := q) (a := a) hs1 hs4 YW hj
  have h1Z : (((origin * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) +
                s * (∑ i ∈ range (zo64 s 1), i * count q B (zc s) 1 a i)) +
               s * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) : ℕ) : ℤ) = (Uf s q B 1 a j : ℤ) := by
    exact_mod_cast hk1
  have hr2 := zcu64 (s := s) (q := q) (k := 2) (w := 2) (f := index (zc s)) (c := a) (wEff := K4_64 s 2 2 true) (useHi := false) hk2.1 hk2.2.1 hk2.2.2 rfl (by simp [K4_64])
  have hr3 := zcu64 (s := s) (q := q) (k := 3) (w := 3) (f := index (zc s)) (c := a) (wEff := K4_64 s 3 3 true) (useHi := true) hk3.1 hk3.2.1 hk3.2.2 rfl (by simp [K4_64])
  have hr4 := zcu64 (s := s) (q := q) (k := 4) (w := w4) (f := f4) (c := a) (wEff := K4_64 s 4 w4 true) (useHi := false) hk4.1 hk4.2.1 hk4.2.2 rfl (by simp [K4_64])
  have hr5 := zcu64 (s := s) (q := q) (k := 5) (w := w5) (f := f5) (c := a) (wEff := K4_64 s 5 w5 true) (useHi := true) hk5.1 hk5.2.1 hk5.2.2 rfl (by simp [K4_64])
  have hr6 := zcu64 (s := s) (q := q) (k := 6) (w := w6) (f := f6) (c := a) (wEff := K4_64 s 6 w6 true) (useHi := false) hk6.1 hk6.2.1 hk6.2.2 rfl (by simp [K4_64])
  have hr7 := zs2_64 (s := s) (q := q) (w7 := w7) (f := f7) (c := a) (wEff := K4_64 s 7 w7 true) (useHi := true) h7lt h7ge rfl hsh7_le (by simp [K4_64])
  have hw2' : (K4_64 s 2 2 true : ℤ) = (J0_64 : ℤ) - (rOf s 2 : ℤ) + -(2 * s : ℤ) := by
    have h := (zbe64 (k := 2) (w := 2) hs1 hs4 (by decide) (by decide) (by decide : 2 ≤ 16)).2 (by decide); push_cast at h ⊢; linarith
  have hw3' : (K4_64 s 3 3 true : ℤ) = (J0_64 : ℤ) - (rOf s 3 : ℤ) + (3 * s : ℤ) := by
    have h := (zbe64 (k := 3) (w := 3) hs1 hs4 (by decide) (by decide) (by decide : 3 ≤ 16)).1 (by decide); push_cast at h ⊢; linarith
  have hw4' : (K4_64 s 4 w4 true : ℤ) = (J0_64 : ℤ) - (rOf s 4 : ℤ) + -(w4 * s : ℤ) := by
    have h := (zbe64 (k := 4) (w := w4) hs1 hs4 (by decide) (by decide) hw4).2 (by decide); linarith
  have hw5' := (zbe64 (k := 5) (w := w5) hs1 hs4 (by decide) (by decide) hw5).1 (by decide)
  have hw6' : (K4_64 s 6 w6 true : ℤ) = (J0_64 : ℤ) - (rOf s 6 : ℤ) + -(w6 * s : ℤ) := by
    have h := (zbe64 (k := 6) (w := w6) hs1 hs4 (by decide) (by decide) hw6).2 (by decide); linarith
  have hw7' := (zbe64 (k := 7) (w := w7) hs1 hs4 (by decide) (by decide) hw7).1 (by decide)
  have hsum_cast (w : ℕ) (g : ℕ → ℕ) :
      ∑ p ∈ range (u + 1), ((w : ℤ) + (s * p : ℤ)) * (g p : ℤ) = ((∑ p ∈ range (u + 1), (w + s * p) * g p : ℕ) : ℤ) := by
    push_cast; exact Finset.sum_congr rfl fun p _ => by ring
  have hpf := hpfZ u hu
  rw [← hw3', ← hw5', ← hw7', ← hw2', ← hw4', ← hw6',
      hsum_cast, hsum_cast, hsum_cast, hsum_cast, hsum_cast, hsum_cast, hbaseZ, h1Z] at hpf
  simp only [Bool.false_eq_true, ↓reduceIte] at hr2 hr3 hr4 hr5 hr6 hr7
  rw [zk2_64, zi6_64 (k := 2), ziV_64 (k := 3)]
  dsimp only [Yb] at hpf
  have z2 := congrArg (Nat.cast (R := ℤ)) hr2; rw [Nat.cast_add] at z2
  have z3 := congrArg (Nat.cast (R := ℤ)) hr3; rw [Nat.cast_add] at z3
  have z4 := congrArg (Nat.cast (R := ℤ)) hr4; rw [Nat.cast_add] at z4
  have z5 := congrArg (Nat.cast (R := ℤ)) hr5; rw [Nat.cast_add] at z5
  have z6 := congrArg (Nat.cast (R := ℤ)) hr6; rw [Nat.cast_add] at z6
  have z7 := congrArg (Nat.cast (R := ℤ)) hr7
  linarith only [hpf, z2, z3, z4, z5, z6, z7]

-- ============================================================
-- 8. Bool & Word Packing Helpers + zi0_64
-- ============================================================
theorem zbl64 {a b : Bool} (h : (a || b) ≠ true) : a ≠ true ∧ b ≠ true := by cases a <;> cases b <;> simp at h ⊢
theorem F2_64 {a : Bool} (h : (!a) ≠ true) : a = true := by cases a <;> simp at h ⊢
theorem Fj64 {a b : Bool} (h : (!a || !b) ≠ true) : a = true ∧ b = true := by
  have ⟨h1, h2⟩ := zbl64 h; exact ⟨F2_64 h1, F2_64 h2⟩
theorem zkc64 {a b c : Bool} (h : (!a || !b || !c) ≠ true) : a = true ∧ b = true ∧ c = true := by
  have ⟨h1, hc⟩ := zbl64 h; have ⟨ha, hb⟩ := Fj64 h1; exact ⟨ha, hb, F2_64 hc⟩
theorem zfG64 {a b c d : Bool} (h : (!a || !b || !c || !d) ≠ true) : a = true ∧ b = true ∧ c = true ∧ d = true := by
  have ⟨h1, hd⟩ := zbl64 h; have ⟨ha, hb, hc⟩ := zkc64 h1; exact ⟨ha, hb, hc, F2_64 hd⟩
theorem zrm64 {a b c d e f : Bool} (h : (!a || !b || !c || !d || !e || !f) ≠ true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true := by
  have ⟨h1, hf⟩ := zbl64 h; have ⟨h2, he⟩ := zbl64 h1
  have ⟨ha, hb, hc, hd⟩ := zfG64 h2; exact ⟨ha, hb, hc, hd, F2_64 he, F2_64 hf⟩

theorem Qw64 {b n x y : ℕ} {f g : ℕ → ℕ} (hx : x = word b n f) (hy : y = word b n g) :
    Nat.add x y = word b n (fun i => f i + g i) := by subst hx; subst hy; rw [Zg, Z2]

theorem Jz64 {W4 n o : ℕ} (hW4 : 0 < W4) (ho : o = zm W4 n) :
    Nat.mul o ZI = word (2 ^ W4) n (fun _ => ZI) := by
  subst ho; rw [Zh, QG W4 n hW4, ZQ]; exact zT fun _ _ => Nat.one_mul _

theorem YU64 {W4 n top x y : ℕ} (hW4 : 0 < W4) {f g : ℕ → ℕ}
    (hf : ∀ m < n, f m < 2 ^ (W4 - 1)) (hg : ∀ m < n, g m < 2 ^ (W4 - 1))
    (htop : top = Nat.shiftLeft (zm W4 n) (Nat.sub W4 1))
    (hx : x = word (2 ^ W4) n f) (hy : y = word (2 ^ W4) n g)
    (hok : Zq top x y = true) : ∀ m < n, f m ≤ g m := by
  subst htop; subst hx; subst hy; rw [ZP, Nat.shiftLeft_eq] at hok; exact KZ hW4 hf hg hok

theorem VV64 {W4 M4 n x m : ℕ} (hn : n ≤ M4) (f : ℕ → ℕ) (hf : ∀ m < M4, f m < 2 ^ W4)
    (hx : x = word (2 ^ W4) M4 f) (hm : m = Nat.sub (Nat.shiftLeft 1 (Nat.mul W4 n)) 1) :
    Nat.land x m = word (2 ^ W4) n f := by
  subst hx; subst hm; rw [K5 f hf]; exact zT fun m hm => by rw [if_pos (by omega)]

theorem Us64 {W4 M4 QP x : ℕ} (hM : QP = M4 - 1) (f : ℕ → ℕ) (hf : ∀ m < M4, f m < 2 ^ W4)
    (hx : x = word (2 ^ W4) M4 f) :
    Nat.shiftRight x W4 = word (2 ^ W4) QP (fun m => f (1 + m)) := by
  subst hM; subst hx; have h1 : Nat.mul W4 1 = W4 := by rw [Zh, Nat.mul_one]
  simpa only [h1] using EY (w := W4) (L := M4) (k := 1) f hf

theorem zi0_64 {t0 t1 m104 : ℕ} {ms : List ℕ} {f0 f1 : ℕ → ℕ}
    (ht0 : t0 = word (2 ^ 104) 34912 f0) (ht1 : t1 = word (2 ^ 104) 34911 f1)
    (hf0 : ∀ m < 34912, f0 m < 2 ^ 104) (hf1 : ∀ m < 34911, f1 m < 2 ^ 104)
    (hms : ms = Q8 16 104 208)
    (hm : m104 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 69823)) 1) :
    Nat.land (Nat.add (VI 104 208 ms t0) (Nat.shiftLeft (VI 104 208 ms t1) 104)) m104 =
      word (2 ^ 104) 69823 (fun k => if k % 2 = 0 then f0 (k / 2) else f1 (k / 2)) := by
  rw [ht0, ht1, hms]
  have h208 : (208 : ℕ) = 2 * 104 := rfl
  have hex0 : VI 104 208 (Q8 16 104 208) (word (2 ^ 104) 34912 f0) =
      word (2 ^ 104) (2 ^ 16 * 2) (fun k => if k % 2 = 0 ∧ k / 2 < 34912 then f0 (k / 2) else 0) := by
    rw [Z9 (by decide : 34912 ≤ 2 ^ 16), h208,
        zaG (d := 16) (w := 104) (c := 2) (by decide) (by decide) _
          (fun m _ => by split_ifs with h; exact hf0 m h; exact Nat.two_pow_pos 104)]
    exact zT fun k _ => by by_cases h1 : k % 2 = 0 <;> by_cases h2 : k / 2 < 34912 <;> simp [h1, h2]
  have hex1 : VI 104 208 (Q8 16 104 208) (word (2 ^ 104) 34911 f1) =
      word (2 ^ 104) (2 ^ 16 * 2) (fun k => if k % 2 = 0 ∧ k / 2 < 34911 then f1 (k / 2) else 0) := by
    rw [Z9 (by decide : 34911 ≤ 2 ^ 16), h208,
        zaG (d := 16) (w := 104) (c := 2) (by decide) (by decide) _
          (fun m _ => by split_ifs with h; exact hf1 m h; exact Nat.two_pow_pos 104)]
    exact zT fun k _ => by by_cases h1 : k % 2 = 0 <;> by_cases h2 : k / 2 < 34911 <;> simp [h1, h2]
  have hsh1 : Nat.shiftLeft (word (2 ^ 104) (2 ^ 16 * 2) (fun k => if k % 2 = 0 ∧ k / 2 < 34911 then f1 (k / 2) else 0)) 104 =
      word (2 ^ 104) (1 + 2 ^ 16 * 2) (fun k => if k < 1 then 0 else if (k - 1) % 2 = 0 ∧ (k - 1) / 2 < 34911 then f1 ((k - 1) / 2) else 0) := by
    simpa only [Zh, Nat.mul_one] using Ft (w := 104) (L := 2 ^ 16 * 2) (k := 1) _
  rw [hex0, hex1, hsh1, Zg, Z9 (by decide : 2 ^ 16 * 2 ≤ 1 + 2 ^ 16 * 2), Z2]
  have YX : ∀ k < 1 + 2 ^ 16 * 2,
      ((if k < 2 ^ 16 * 2 then if k % 2 = 0 ∧ k / 2 < 34912 then f0 (k / 2) else 0 else 0) +
       (if k < 1 then 0 else if (k - 1) % 2 = 0 ∧ (k - 1) / 2 < 34911 then f1 ((k - 1) / 2) else 0)) < 2 ^ 104 := fun k _ => by
    by_cases hpar : k % 2 = 0
    · by_cases hk0 : k < 1
      · rw [if_pos hk0, Nat.add_zero]; split_ifs with h1 h2; exact hf0 _ h2.2; exact Nat.two_pow_pos 104; exact Nat.two_pow_pos 104
      · have hodd : ¬ ((k - 1) % 2 = 0 ∧ (k - 1) / 2 < 34911) := by intro ⟨h, _⟩; omega
        rw [if_neg hk0, if_neg hodd, Nat.add_zero]; split_ifs with h1 h2; exact hf0 _ h2.2; exact Nat.two_pow_pos 104; exact Nat.two_pow_pos 104
    · have hev : ¬ (k % 2 = 0 ∧ k / 2 < 34912) := fun h => hpar h.1
      simp only [hev, ↓reduceIte, ite_self, Nat.zero_add]
      split_ifs with h1 h2; exact Nat.two_pow_pos 104; exact hf1 _ h2.2; exact Nat.two_pow_pos 104
  rw [hm, K5 _ YX]
  refine zT (b := 2 ^ 104) (n := 69823) fun k hk => ?_
  rw [if_pos (by omega : k < 1 + 2 ^ 16 * 2), if_pos (by omega : k < 2 ^ 16 * 2)]
  by_cases hpar : k % 2 = 0
  · rw [if_pos hpar, if_pos ⟨hpar, by omega⟩]
    by_cases hk0 : k < 1; rw [if_pos hk0, Nat.add_zero]; rw [if_neg hk0, if_neg (by intro ⟨h, _⟩; omega), Nat.add_zero]
  · rw [if_neg hpar, if_neg (fun h => hpar h.1), Nat.zero_add, if_neg (by omega),
        if_pos ⟨by omega, by omega⟩, show (k - 1) / 2 = k / 2 by omega]

theorem Q9_64 {q : ℕ} {P : ℕ → Prop} {res : List ℕ}
    (hvu : Qb q res = true)
    (h : ∀ idx < res.length, P (res.getD idx 0)) :
    ∀ a, a < q → a.Coprime q → P a := by
  intro a ha hc
  obtain ⟨idx, hlt, heq⟩ := (YZ hvu).2.2 a ha hc
  rw [← heq]; exact h idx hlt

-- ============================================================
-- 9. Upper-bound-only Evaluators: UU_hi, zdf_hi, zdg_hi
-- ============================================================
noncomputable def UU_hi (s W W2 W4 M4 QE w4 w5 w6 w7 : ℕ)
    (ZU YR Yd Kb UG Y4 Qq Qe : ℕ)
    (idxW2 Qt : List ℕ)
    (b1 : ℕ) (e2 e3 e4 e5 e6 : ℕ × ℕ × ℕ) (c7 : ℕ) :
    Bool × (ℕ × ℕ × ℕ × ℕ) :=
  let sh7h := Zn64 s w7 true
  let (w2, p2H, _) := e2
  let (w3, _, p3H) := e3
  let (w4v, p4H, _) := e4
  let (w5v, _, p5H) := e5
  let (w6v, p6H, _) := e6
  zb (zcy W sh7h Y4 (VI W (Nat.mul 4 W) Qt c7)) fun w7v =>
  Yq (zcD Qq Qe b1) fun s10 s11 =>
  zb (Nat.add (Nat.add (Nat.mul origin s10) (Nat.mul s s11)) (Nat.mul s s10)) fun pre1H =>
  zb (Nat.add Yc (Nat.add (Nat.mul 420 pre1H) (Nat.add (Nat.mul 140 p3H) (Nat.mul 84 p5H)))) fun posH =>
  zb (Nat.add (Nat.mul 210 p2H) (Nat.add (Nat.mul 105 p4H) (Nat.mul 70 p6H))) fun negH =>
  if !Nat.ble negH posH then (false, (0, 0, 0, 0))
  else
    zb (Nat.sub posH negH) fun baseH =>
    if !Nat.ble baseH Je then (false, (0, 0, 0, 0))
    else
      Yq (QO W Yd w2) fun e2e o2 =>
      Yq (QO W Yd w3) fun e3e o3 =>
      Yq (QO W Yd w4v) fun e4e o4 =>
      Yq (QO W Yd w5v) fun e5e o5 =>
      Yq (QO W Yd w6v) fun e6e o6 =>
      Yq (QO W Yd w7v) fun e7e o7 =>
      Yq (Ks W2 e3e o3 3) fun h3e h3o =>
      Yq (Ks W2 e5e o5 w5) fun h5e h5o =>
      (true,
       UV W2 W4 M4 QE s J0_64
         (Qf s true) (Qg s true) (Qh s w4 true) (Qi s w5 true) (Qj s w6 true) (Qk s w7 true)
         ZU YR Kb UG idxW2 true baseH
         e2e o2 h3e h3o e4e o4 h5e h5o e6e o6 e7e o7)

set_option maxHeartbeats 1800000 in
theorem zbz_hi {q s a W W2 W4 M4 M2 P6 QE d7 B0 c4 c5 w4 w5 : ℕ}
    {Z0 : zf B 4 → ℕ} {Z3 : zf B 5 → ℕ} {Z4 : zf B 6 → ℕ} {ZX : zf B 7 → ℕ}
    {ZU YR Yd Kb UG Y4 Qq Qe : ℕ}
    {idxW2 Qt : List ℕ}
    {pH0 pH1 pH2 pH3 : ℕ}
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (YW : s ∣ zw)
    (hWs : W = zV s) (I8 : W2 = 2 * W) (zbT : W4 = 4 * W)
    (hB0 : B0 = if s = 2 then VG else if s = 3 then Vb else Ke)
    (hM4 : M4 = if s = 2 then 34912 else if s = 3 then 23275 else 17456)
    (hM2 : M2 = if s = 2 then 185016 else if s = 3 then 123344 else 92508)
    (hP6 : P6 = if s = 2 then 61672 else if s = 3 then 41115 else 30836)
    (hidxD : QE = if s = 2 then 17 else if s = 3 then 16 else 16)
    (hd7 : d7 = if s = 2 then 14 else if s = 3 then 14 else 13)
    (hc4 : 1 ≤ c4) (hc5 : 1 ≤ c5)
    (hw4 : 4 ≤ w4 ∧ w4 ≤ 6) (hw4_s3 : s = 3 → w4 = 4) (hw5 : 5 ≤ w5 ∧ w5 ≤ 12)
    (hb4 : zH s c4 (w4 - 4) Z0) (hb5 : zH s c5 (w5 - 5) Z3)
    (hb6 : zH s 4 6 Z4) (hb7 : zH s 4 9 ZX)
    (hL4 : c4 * L_c64 s 4 c4 + (w4 - 4) ≤ zo64 s 4) (hL5 : c5 * L_c64 s 5 c5 + (w5 - 5) ≤ zo64 s 5)
    (hL6 : 4 * L_c64 s 6 4 + 6 ≤ zo64 s 6) (hL7 : 4 * L_c64 s 7 4 + 9 ≤ zo64 s 7)
    (honesB0 : ZU = Nat.mul (zm W2 (2 * M4 + 8)) B0)
    (hmaskN52 : YR = Nat.sub (Nat.shiftLeft 1 (Nat.mul W2 (2 * M4))) 1)
    (hmask2W : Yd = Nat.mul (zm W2 (2 * M4 + 8)) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hmask2_W2 : Kb = Nat.mul (zm W4 M4) (Nat.sub (Nat.shiftLeft 1 W2) 1))
    (hmaskW4 : UG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W4 M4)) 1)
    (hmaskWinW : Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul W (4 * M4))) 1)
    (JZ : Qq = Nat.mul (zm 16 M2) (Nat.sub (Nat.shiftLeft 1 8) 1))
    (J1 : Qe = Nat.mul (zm 48 P6) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (hidxW2 : idxW2 = JG QE W2)
    (hmsExp7 : Qt = Q8 d7 W (Nat.mul 4 W))
    (hfit1 : ∀ i < zo64 s 1, count q B (zc s) 1 a i < 2 ^ 8)
    (heval : UU_hi s W W2 W4 M4 QE w4 w5 12 16
      ZU YR Yd Kb UG Y4 Qq Qe idxW2 Qt
      (word (2 ^ 8) (zo64 s 1) (count q B (zc s) 1 a))
      (word (2 ^ W) (4 * M4 + 16) (fun p => if zl64 s 2 2 + p < zp64 s 2 then zi q B (Yb s 2) a (zl64 s 2 2 + p) else 0),
       ∑ i ∈ range (zl64 s 2 2), (2 * origin + s * i) * zi q B (Yb s 2) a i,
       ∑ i ∈ range (zl64 s 2 2 + 2), (2 * origin + 2 * s + s * i) * zi q B (Yb s 2) a i)
      (word (2 ^ W) (4 * M4 + 16) (fun p => if zl64 s 3 3 + p < zp64 s 3 then zi q B (Yb s 3) a (zl64 s 3 3 + p) else 0),
       ∑ i ∈ range (zl64 s 3 3), (3 * origin + s * i) * zi q B (Yb s 3) a i,
       ∑ i ∈ range (zl64 s 3 3 + 3), (3 * origin + 3 * s + s * i) * zi q B (Yb s 3) a i)
      (word (2 ^ W) (4 * M4 + 16) (fun p => if zl64 s 4 w4 + p < c4 * L_c64 s 4 c4 then zi q B (zq c4 Z0) a (zl64 s 4 w4 + p) else 0),
       ∑ i ∈ range (zl64 s 4 w4), (4 * origin + s * i) * zi q B (zq c4 Z0) a i,
       ∑ i ∈ range (zl64 s 4 w4 + w4), (4 * origin + w4 * s + s * i) * zi q B (zq c4 Z0) a i)
      (word (2 ^ W) (4 * M4 + 16) (fun p => if zl64 s 5 w5 + p < c5 * L_c64 s 5 c5 then zi q B (zq c5 Z3) a (zl64 s 5 w5 + p) else 0),
       ∑ i ∈ range (zl64 s 5 w5), (5 * origin + s * i) * zi q B (zq c5 Z3) a i,
       ∑ i ∈ range (zl64 s 5 w5 + w5), (5 * origin + w5 * s + s * i) * zi q B (zq c5 Z3) a i)
      (word (2 ^ W) (4 * M4 + 16) (fun p => if zl64 s 6 12 + p < 4 * L_c64 s 6 4 then zi q B (zq 4 Z4) a (zl64 s 6 12 + p) else 0),
       ∑ i ∈ range (zl64 s 6 12), (6 * origin + s * i) * zi q B (zq 4 Z4) a i,
       ∑ i ∈ range (zl64 s 6 12 + 12), (6 * origin + 12 * s + s * i) * zi q B (zq 4 Z4) a i)
      (word (2 ^ W) (L_c64 s 7 4) (zi q B ZX a)) =
      (true, (pH0, pH1, pH2, pH3))) :
    ∃ pfH : ℕ → ℕ,
      pH0 = word (2 ^ W4) M4 (fun m => pfH (4 * m)) ∧ pH1 = word (2 ^ W4) M4 (fun m => pfH (4 * m + 1)) ∧
      pH2 = word (2 ^ W4) M4 (fun m => pfH (4 * m + 2)) ∧ pH3 = word (2 ^ W4) M4 (fun m => pfH (4 * m + 3)) ∧
      (∀ u < 4 * M4, pfH u < 2 ^ 80) ∧
      (∀ u < 4 * M4, ∀ j, J0_64 ≤ j →
        (Zl s 2 2 false ≤ j ∧ (j - Zl s 2 2 false) / s = zx64 s 2 2 true + u ∧ zx64 s 2 2 true + u < zp64 s 2) →
        (Zl s 3 3 true ≤ j ∧ (j - Zl s 3 3 true) / s = zx64 s 3 3 true + u ∧ zx64 s 3 3 true + u < zp64 s 3) →
        (Zl s 4 w4 false ≤ j ∧ (j - Zl s 4 w4 false) / s = zx64 s 4 w4 true + u ∧ zx64 s 4 w4 true + u < c4 * L_c64 s 4 c4) →
        (Zl s 5 w5 true ≤ j ∧ (j - Zl s 5 w5 true) / s = zx64 s 5 w5 true + u ∧ zx64 s 5 w5 true + u < c5 * L_c64 s 5 c5) →
        (Zl s 6 12 false ≤ j ∧ (j - Zl s 6 12 false) / s = zx64 s 6 12 true + u ∧ zx64 s 6 12 true + u < 4 * L_c64 s 6 4) →
        (j < Zl s 7 16 true → u < Zn64 s 16 true) →
        (Zl s 7 16 true ≤ j → Zn64 s 16 true ≤ u ∧ (j - Zl s 7 16 true) / s = u - Zn64 s 16 true ∧ u - Zn64 s 16 true < 4 * L_c64 s 7 4) →
        (pfH u : ℤ) = (ZR B0 s J0_64 u : ℤ) + (Yc : ℤ) + (VX s q w4 w5 12 16 (zq c4 Z0) (zq c5 Z3) (zq 4 Z4) (zq 4 ZX) a j).hi) := by
  subst hWs; subst I8; subst zbT
  set W := zV s
  have hW1 : 26 ≤ W := by dsimp only [W, zV]; split_ifs <;> decide
  have hW2 : W ≤ 27 := by dsimp only [W, zV]; split_ifs <;> decide
  have KE : 0 < W := by omega
  have zbU : 2 ^ W < 2 ^ (2 * W) := Nat.pow_lt_pow_right (by decide) (by omega)
  have zpo : zo64 s 1 = 2 * M2 := by interval_cases s <;> subst hM2 <;> decide +kernel
  have zpt : M2 ≤ 3 * P6 := by interval_cases s <;> subst hM2 <;> subst hP6 <;> decide
  have zpw : P6 ≤ 123344 := by interval_cases s <;> subst hP6 <;> decide
  have Eh : 1 ≤ M4 := by interval_cases s <;> subst hM4 <;> decide
  have zbO : M4 ≤ 69824 := by interval_cases s <;> subst hM4 <;> decide
  have hidx_le : 2 * M4 ≤ 2 ^ QE := by interval_cases s <;> subst hM4 <;> subst hidxD <;> decide +kernel
  have ziI : L_c64 s 7 4 ≤ 2 ^ d7 := by interval_cases s <;> subst hd7 <;> decide +kernel
  have hsh7_le_H : s * Zn64 s 16 true ≤ Y9 s 7 16 true := by interval_cases s <;> decide +kernel
  have hqm_ev : ∀ k w, 2 ≤ k → k ≤ 6 → k % 2 = 0 → w ≤ 16 → zx64 s k w true = zl64 s k w := fun k w _ _ hpar _ => by
    unfold zx64 zl64 Zl; simp only [hpar, Nat.zero_ne_one, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hqm_od : ∀ k w, 2 ≤ k → k ≤ 6 → k % 2 = 1 → w ≤ 16 → zx64 s k w true = zl64 s k w + w := fun k w _ hk6 hpar hw => by
    unfold zx64 zl64 Zl; simp only [hpar, ↓reduceIte]
    have hws : w * s ≤ 16 * 4 := Nat.mul_le_mul hw hs4
    have hko : k * origin ≤ 6 * origin := Nat.mul_le_mul_right origin hk6
    have h1 : J0_64 - k * origin = (J0_64 - (k * origin + w * s)) + w * s := by dsimp only [J0_64, origin] at *; omega
    rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < s)]
  have hq2 := hqm_ev 2 2 (by decide) (by decide) (by decide) (by decide)
  have hq3 := hqm_od 3 3 (by decide) (by decide) (by decide) (by decide)
  have hq4 := hqm_ev 4 w4 (by decide) (by decide) (by decide) (by omega)
  have hq5 := hqm_od 5 w5 (by decide) (by decide) (by decide) (by omega)
  have hq6 := hqm_ev 6 12 (by decide) (by decide) (by decide) (by decide)
  have hc2_cap : ∀ i < zp64 s 2, zi q B (Yb s 2) a i ≤ Y2_64 s 2 := fun i hi => by
    dsimp only [Yb]; rw [It]
    have hle : zp64 s 2 ≤ zo64 s 2 := by interval_cases s <;> decide +kernel
    exact (zaE q B (zc s) 2 a i).trans (FY64 (by omega) hs4 (by decide) (by decide) (hi.trans_le hle))
  have hc3_cap : ∀ i < zp64 s 3, zi q B (Yb s 3) a i ≤ Y2_64 s 3 := fun i hi => by
    dsimp only [Yb]; rw [It]
    have hle : zp64 s 3 ≤ zo64 s 3 := by interval_cases s <;> decide +kernel
    exact (zaE q B (zc s) 3 a i).trans (FY64 (by omega) hs4 (by decide) (by decide) (hi.trans_le hle))
  have hc4_cap : ∀ i < c4 * L_c64 s 4 c4, zi q B (zq c4 Z0) a i ≤ (w4 - 4 + 1) * Y2_64 s 4 := fun i hi =>
    UT64 (by omega) hs4 (by decide) (by decide) hc4 hb4 hi hL4
  have hc4_cap3 : ∀ i < c4 * L_c64 s 4 c4, zi q B (zq c4 Z0) a i ≤ 3 * Y2_64 s 4 := fun i hi =>
    (hc4_cap i hi).trans (Nat.mul_le_mul_right _ (by omega))
  have hc4_ltW : ∀ i < c4 * L_c64 s 4 c4, zi q B (zq c4 Z0) a i < 2 ^ W := fun i hi => by
    have h := hc4_cap i hi; dsimp only [W]
    interval_cases s
    · simp [Y2_64, zV] at h ⊢; omega
    · have h4 := hw4_s3 rfl; subst h4; simp [Y2_64, zV] at h ⊢; omega
    · simp [Y2_64, zV] at h ⊢; omega
  have hc5_cap : ∀ i < c5 * L_c64 s 5 c5, zi q B (zq c5 Z3) a i ≤ 8 * Y2_64 s 5 := fun i hi =>
    (UT64 (by omega) hs4 (by decide) (by decide) hc5 hb5 hi hL5).trans (Nat.mul_le_mul_right _ (by omega))
  have hc6_cap : ∀ i < 4 * L_c64 s 6 4, zi q B (zq 4 Z4) a i ≤ 7 * Y2_64 s 6 := fun i hi =>
    UT64 (by omega) hs4 (by decide) (by decide) (by decide) hb6 hi hL6
  have hc7_cap : ∀ i < 4 * L_c64 s 7 4, zi q B (zq 4 ZX) a i ≤ 10 * Y2_64 s 7 := fun i hi =>
    UT64 (by omega) hs4 (by decide) (by decide) (by decide) hb7 hi hL7
  have hcap_ltW : ∀ k (m : ℕ), 2 ≤ k → k ≤ 7 → k ≠ 4 → m ≤ (if k = 2 then 1 else if k = 3 then 1 else if k = 5 then 8 else if k = 6 then 7 else 10) * Y2_64 s k → m < 2 ^ W := by
    intro k m hk2 hk7 hk4 hm; dsimp only [W]; interval_cases s <;> interval_cases k <;> try contradiction
    all_goals (simp [Y2_64, zV] at hm ⊢; omega)
  have hc7_idx_lt : ∀ i < L_c64 s 7 4, zi q B ZX a i < 2 ^ W := fun i hi => by
    have h := hc7_cap (4 * i) (Nat.mul_lt_mul_of_pos_left hi (by decide))
    rw [KA (by decide), Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ (by decide)] at h
    exact hcap_ltW 7 _ (by decide) (by decide) (by decide) h
  have hexp7 : VI W (Nat.mul 4 W) Qt (word (2 ^ W) (L_c64 s 7 4) (zi q B ZX a)) =
      word (2 ^ W) (4 * L_c64 s 7 4) (zi q B (zq 4 ZX) a) := by
    rw [hmsExp7, Z9 ziI, Zh,
        zaG KE (by decide : 1 ≤ 4) _ (fun i _ => by split_ifs with h; exact hc7_idx_lt i h; exact Nat.two_pow_pos W)]
    rw [show 2 ^ d7 * 4 = 4 * 2 ^ d7 by ring, Z9 (Nat.mul_le_mul_left 4 ziI)]
    refine zT fun j _ => ?_; rw [KA (by decide)]
    by_cases Ye : j % 4 = 0
    · rw [if_pos Ye, if_pos Ye]
      have hiff : j / 4 < L_c64 s 7 4 ↔ j < 4 * L_c64 s 7 4 := by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
      by_cases hj : j / 4 < L_c64 s 7 4; rw [if_pos hj, if_pos (hiff.mp hj)]; rw [if_neg hj, if_neg (fun h => hj (hiff.mpr h))]
    · rw [if_neg Ye, if_neg Ye]; split_ifs <;> rfl
  unfold UU_hi at heval; dsimp only at heval; simp only [bindN_eq, Kg] at heval
  rw [hexp7, zf0_64 hmaskWinW _ (fun i hi => hcap_ltW 7 _ (by decide) (by decide) (by decide) (hc7_cap i hi)),
      zf5_64 zpo zpt zpw JZ J1 _ hfit1] at heval
  generalize hposH_def : Nat.add Yc _ = posH at heval
  generalize hnegH_def : Nat.add (Nat.mul 210 _) _ = negH at heval
  by_cases hcond1 : (!Nat.ble negH posH) = true
  · rw [if_pos hcond1] at heval; simp at heval
  · rw [if_neg hcond1] at heval
    have hleH : negH ≤ posH := Nat.le_of_ble_eq_true (F2_64 hcond1)
    set baseH := Nat.sub posH negH
    by_cases hcond2 : (!Nat.ble baseH Je) = true
    · rw [if_pos hcond2] at heval; simp at heval
    · rw [if_neg hcond2] at heval
      have hbH_lt : baseH < 2 ^ 69 := by have h1 : baseH ≤ Je := Nat.le_of_ble_eq_true (F2_64 hcond2); dsimp only [Je] at h1; omega
      have hspW : ∀ (g : ℕ → ℕ), (∀ p < 4 * M4 + 16, g p < 2 ^ W) →
          QO W Yd (word (2 ^ W) (4 * M4 + 16) g) =
            (word (2 ^ (2 * W)) (2 * M4 + 8) (fun r => g (2 * r)), word (2 ^ (2 * W)) (2 * M4 + 8) (fun r => g (2 * r + 1))) := fun g hg => by
        have hdim : 4 * M4 + 16 = 2 * (2 * M4 + 8) := by omega
        rw [hdim]; exact ER64 KE rfl hmask2W g (by rwa [← hdim])
      have hspW7 : ∀ (g : ℕ → ℕ), (∀ p < 4 * M4, g p < 2 ^ W) →
          QO W Yd (word (2 ^ W) (4 * M4) g) =
            (word (2 ^ (2 * W)) (2 * M4) (fun r => g (2 * r)), word (2 ^ (2 * W)) (2 * M4) (fun r => g (2 * r + 1))) := fun g hg => by
        rw [Z9 (by omega : 4 * M4 ≤ 4 * M4 + 16), hspW _ (fun p _ => by split_ifs with h; exact hg p h; exact Nat.two_pow_pos W)]
        refine Prod.ext ?_ ?_
        · dsimp only; rw [Z9 (by omega : 2 * M4 ≤ 2 * M4 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * M4 <;> simp [h, show 2 * r < 4 * M4 ↔ r < 2 * M4 by omega]
        · dsimp only; rw [Z9 (by omega : 2 * M4 ≤ 2 * M4 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * M4 <;> simp [h, show 2 * r + 1 < 4 * M4 ↔ r < 2 * M4 by omega]
      rw [hspW _ (fun p _ => by split_ifs with h; exact hcap_ltW 2 _ (by decide) (by decide) (by decide) (by simpa using hc2_cap _ h); exact Nat.two_pow_pos W),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_ltW 3 _ (by decide) (by decide) (by decide) (by simpa using hc3_cap _ h); exact Nat.two_pow_pos W),
          hspW _ (fun p _ => by split_ifs with h; exact hc4_ltW _ h; exact Nat.two_pow_pos W),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_ltW 5 _ (by decide) (by decide) (by decide) (hc5_cap _ h); exact Nat.two_pow_pos W),
          hspW _ (fun p _ => by split_ifs with h; exact hcap_ltW 6 _ (by decide) (by decide) (by decide) (hc6_cap _ h); exact Nat.two_pow_pos W),
          hspW7 _ (fun p _ => by split_ifs with h; exact hcap_ltW 7 _ (by decide) (by decide) (by decide) (hc7_cap _ h.2); exact Nat.two_pow_pos W)] at heval
      dsimp only at heval
      rw [K0_64 (W2 := 2 * W) (N52 := 2 * M4) (k := 3) (by decide)
            (fun p => if zl64 s 3 3 + p < zp64 s 3 then zi q B (Yb s 3) a (zl64 s 3 3 + p) else 0)
            (fun p _ => by split_ifs with h; exact (hcap_ltW 3 _ (by decide) (by decide) (by decide) (by simpa using hc3_cap _ h)).trans zbU; exact Nat.two_pow_pos _),
          K0_64 (W2 := 2 * W) (N52 := 2 * M4) (k := w5) (by omega)
            (fun p => if zl64 s 5 w5 + p < c5 * L_c64 s 5 c5 then zi q B (zq c5 Z3) a (zl64 s 5 w5 + p) else 0)
            (fun p _ => by split_ifs with h; exact (hcap_ltW 5 _ (by decide) (by decide) (by decide) (hc5_cap _ h)).trans zbU; exact Nat.two_pow_pos _)] at heval
      dsimp only at heval
      have hk7H_pad : ∀ (g : ℕ → ℕ),
          word (2 ^ (2 * W)) (2 * M4) (fun r => g (2 * r)) = word (2 ^ (2 * W)) (2 * M4 + 8) (fun r => if 2 * r < 4 * M4 then g (2 * r) else 0) ∧
          word (2 ^ (2 * W)) (2 * M4) (fun r => g (2 * r + 1)) = word (2 ^ (2 * W)) (2 * M4 + 8) (fun r => if 2 * r + 1 < 4 * M4 then g (2 * r + 1) else 0) := fun g => by
        constructor
        · rw [Z9 (by omega : 2 * M4 ≤ 2 * M4 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * M4 <;> simp [h, show 2 * r < 4 * M4 ↔ r < 2 * M4 by omega]
        · rw [Z9 (by omega : 2 * M4 ≤ 2 * M4 + 8)]; exact zT fun r _ => by by_cases h : r < 2 * M4 <;> simp [h, show 2 * r + 1 < 4 * M4 ↔ r < 2 * M4 by omega]
      let f2H : ℕ → ℕ := fun p => if zl64 s 2 2 + p < zp64 s 2 then zi q B (Yb s 2) a (zl64 s 2 2 + p) else 0
      let f3H : ℕ → ℕ := fun p => if p + 3 < 2 * (2 * M4 + 8) then (if zl64 s 3 3 + (p + 3) < zp64 s 3 then zi q B (Yb s 3) a (zl64 s 3 3 + (p + 3)) else 0) else 0
      let f4H : ℕ → ℕ := fun p => if zl64 s 4 w4 + p < c4 * L_c64 s 4 c4 then zi q B (zq c4 Z0) a (zl64 s 4 w4 + p) else 0
      let f5H : ℕ → ℕ := fun p => if p + w5 < 2 * (2 * M4 + 8) then (if zl64 s 5 w5 + (p + w5) < c5 * L_c64 s 5 c5 then zi q B (zq c5 Z3) a (zl64 s 5 w5 + (p + w5)) else 0) else 0
      let f6H : ℕ → ℕ := fun p => if zl64 s 6 12 + p < 4 * L_c64 s 6 4 then zi q B (zq 4 Z4) a (zl64 s 6 12 + p) else 0
      let f7H : ℕ → ℕ := fun p => if p < 4 * M4 then (if Zn64 s 16 true ≤ p ∧ p - Zn64 s 16 true < 4 * L_c64 s 7 4 then zi q B (zq 4 ZX) a (p - Zn64 s 16 true) else 0) else 0
      have hbH := zgR64 (f2 := f2H) (f3 := f3H) (f4 := f4H) (f5 := f5H) (f6 := f6H) (f7 := f7H) true hs2 hs4 hB0 hM4 hw4 hw5 rfl rfl
        (fun p _ => by dsimp only [f2H]; split_ifs with h; exact hc2_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f3H]; split_ifs with h1 h2; exact hc3_cap _ h2; exact Nat.zero_le _; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f4H]; split_ifs with h; exact hc4_cap3 _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f5H]; split_ifs with h1 h2; exact hc5_cap _ h2; exact Nat.zero_le _; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f6H]; split_ifs with h; exact hc6_cap _ h; exact Nat.zero_le _)
        (fun p _ => by dsimp only [f7H]; split_ifs with h1 h2; exact hc7_cap _ h2.2; exact Nat.zero_le _; exact Nat.zero_le _)
      obtain ⟨pfH, hpfHW, zb2, hpfHZ⟩ := zeB64 (W := W) (W2 := 2 * W) (W4 := 4 * W) (M4 := M4) (QE := QE) (s := s)
        (Jb := J0_64) (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16) (B0 := B0) (Y0 := baseH)
        hW1 hW2 rfl rfl (by omega) hs4 hw4.1 hw5.1 (by decide) (by decide) Eh zbO hidx_le hbH_lt true
        honesB0 hmaskN52 hmask2_W2 hmaskW4 hidxW2 hbH.1 hbH.2.1 hbH.2.2.1 hbH.2.2.2.1 hbH.2.2.2.2
      have hk7H_e := (hk7H_pad (fun p => if Zn64 s 16 true ≤ p ∧ p - Zn64 s 16 true < 4 * L_c64 s 7 4 then zi q B (zq 4 ZX) a (p - Zn64 s 16 true) else 0)).1
      have hk7H_o := (hk7H_pad (fun p => if Zn64 s 16 true ≤ p ∧ p - Zn64 s 16 true < 4 * L_c64 s 7 4 then zi q B (zq 4 ZX) a (p - Zn64 s 16 true) else 0)).2
      rw [hk7H_e, hk7H_o] at heval
      change (true,
        UV (2 * W) (4 * W) M4 QE s J0_64 _ _ _ _ _ _ _ _ _ _ _ true baseH
          (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f2H (2 * r)) (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f2H (2 * r + 1))
          (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f3H (2 * r)) (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f3H (2 * r + 1))
          (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f4H (2 * r)) (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f4H (2 * r + 1))
          (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f5H (2 * r)) (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f5H (2 * r + 1))
          (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f6H (2 * r)) (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f6H (2 * r + 1))
          (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f7H (2 * r)) (word (2 ^ (2 * W)) (2 * M4 + 8) fun r => f7H (2 * r + 1))) = _ at heval
      rw [hpfHW] at heval; simp only [Prod.mk.injEq] at heval
      obtain ⟨_, eH0, eH1, eH2, eH3⟩ := heval
      have hbaseHZ : (baseH : ℤ) = (Yc : ℤ) +
          (420 * ((origin * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) + s * (∑ i ∈ range (zo64 s 1), i * count q B (zc s) 1 a i)) +
                  s * (∑ i ∈ range (zo64 s 1), count q B (zc s) 1 a i) : ℕ) +
           140 * (∑ i ∈ range (zx64 s 3 3 true), (Y9 s 3 3 true + s * i) * zi q B (Yb s 3) a i : ℕ) +
           84 * (∑ i ∈ range (zx64 s 5 w5 true), (Y9 s 5 w5 true + s * i) * zi q B (zq c5 Z3) a i : ℕ)) -
          (210 * (∑ i ∈ range (zx64 s 2 2 true), (Y9 s 2 2 false + s * i) * zi q B (Yb s 2) a i : ℕ) +
           105 * (∑ i ∈ range (zx64 s 4 w4 true), (Y9 s 4 w4 false + s * i) * zi q B (zq c4 Z0) a i : ℕ) +
           70 * (∑ i ∈ range (zx64 s 6 12 true), (Y9 s 6 12 false + s * i) * zi q B (zq 4 Z4) a i : ℕ)) := by
        dsimp only [baseH]; rw [ZN, Int.ofNat_sub hleH, ← hposH_def, ← hnegH_def]
        simp only [Zg, Zh, Y9, Bool.false_eq_true, ↓reduceIte, hq2, hq3, hq4, hq5, hq6]; push_cast; ring
      have sc : ∀ (u' : ℕ), u' < 4 * M4 → ∀ (c : ℤ) (g1 g2 : ℕ → ℕ), (∀ p < 4 * M4, g1 p = g2 p) →
          ∑ p ∈ range (u' + 1), (c + (s * p : ℤ)) * (g1 p : ℤ) = ∑ p ∈ range (u' + 1), (c + (s * p : ℤ)) * (g2 p : ℤ) :=
        fun u' hu' c g1 g2 hg => Finset.sum_congr rfl fun p hp => by rw [hg p (by have := Finset.mem_range.mp hp; omega)]
      have hf2H : ∀ p < 4 * M4, f2H p = if zx64 s 2 2 true + p < zp64 s 2 then zi q B (Yb s 2) a (zx64 s 2 2 true + p) else 0 :=
        fun p _ => by dsimp only [f2H]; rw [hq2]
      have hf3H : ∀ p < 4 * M4, f3H p = if zx64 s 3 3 true + p < zp64 s 3 then zi q B (Yb s 3) a (zx64 s 3 3 true + p) else 0 :=
        fun p hp => by dsimp only [f3H]; rw [if_pos (by omega), show zl64 s 3 3 + (p + 3) = zx64 s 3 3 true + p by omega]
      have hf4H : ∀ p < 4 * M4, f4H p = if zx64 s 4 w4 true + p < c4 * L_c64 s 4 c4 then zi q B (zq c4 Z0) a (zx64 s 4 w4 true + p) else 0 :=
        fun p _ => by dsimp only [f4H]; rw [hq4]
      have hf5H : ∀ p < 4 * M4, f5H p = if zx64 s 5 w5 true + p < c5 * L_c64 s 5 c5 then zi q B (zq c5 Z3) a (zx64 s 5 w5 true + p) else 0 :=
        fun p hp => by dsimp only [f5H]; rw [if_pos (by omega), show zl64 s 5 w5 + (p + w5) = zx64 s 5 w5 true + p by omega]
      have hf6H : ∀ p < 4 * M4, f6H p = if zx64 s 6 12 true + p < 4 * L_c64 s 6 4 then zi q B (zq 4 Z4) a (zx64 s 6 12 true + p) else 0 :=
        fun p _ => by dsimp only [f6H]; rw [hq6]
      have hf7H : ∀ p < 4 * M4, f7H p = if Zn64 s 16 true ≤ p ∧ p - Zn64 s 16 true < 4 * L_c64 s 7 4 then zi q B (zq 4 ZX) a (p - Zn64 s 16 true) else 0 :=
        fun p hp => by dsimp only [f7H]; rw [if_pos hp]
      refine ⟨pfH, eH0.symm, eH1.symm, eH2.symm, eH3.symm, zb2, ?_⟩
      intro u hu j hj hk2 hk3 hk4 hk5 hk6 h7lt h7ge
      exact zaY_hi (q := q) (s := s) (a := a) (M4 := M4) (B0 := B0) (w4 := w4) (w5 := w5) (w6 := 12) (w7 := 16)
        (L4f := c4 * L_c64 s 4 c4) (L5f := c5 * L_c64 s 5 c5) (L6f := 4 * L_c64 s 6 4) (L7f := 4 * L_c64 s 7 4)
        (f4 := zq c4 Z0) (f5 := zq c5 Z3) (f6 := zq 4 Z4) (f7 := zq 4 ZX)
        (Y0 := baseH) (pf := pfH) (by omega) hs4 YW (by omega) (by omega) (by decide) (by decide) hsh7_le_H hbaseHZ
        (fun u' hu' => by
          have h := hpfHZ u' hu'
          simp only [↓reduceIte] at h
          rw [h, sc u' hu' _ _ _ hf2H, sc u' hu' _ _ _ hf3H, sc u' hu' _ _ _ hf4H, sc u' hu' _ _ _ hf5H, sc u' hu' _ _ _ hf6H, sc u' hu' _ _ _ hf7H])
        hu hj hk2 hk3 hk4 hk5 hk6 h7lt h7ge

noncomputable def zdf_hi (w4 w5 w6 w7 : ℕ)
    (ZU YR Yd Qs QL Y4 Qq Qe : ℕ)
    (Vw Qt : List ℕ)
    (b1 : ℕ) (e2 e3 e4 e5 e6 : ℕ × ℕ × ℕ) (c7 : ℕ) :
    Bool × (ℕ × ℕ) :=
  let sh7h := Zn64 1 w7 true
  let (w2, p2H, _) := e2
  let (w3, _, p3H) := e3
  let (w4v, p4H, _) := e4
  let (w5v, _, p5H) := e5
  let (w6v, p6H, _) := e6
  zb (zcy 26 sh7h Y4 (VI 26 104 Qt c7)) fun w7v =>
  Yq (zcD Qq Qe b1) fun s10 s11 =>
  zb (Nat.add (Nat.add (Nat.mul origin s10) s11) s10) fun pre1H =>
  zb (Nat.add Yc (Nat.add (Nat.mul 420 pre1H) (Nat.add (Nat.mul 140 p3H) (Nat.mul 84 p5H)))) fun posH =>
  zb (Nat.add (Nat.mul 210 p2H) (Nat.add (Nat.mul 105 p4H) (Nat.mul 70 p6H))) fun negH =>
  if !Nat.ble negH posH then (false, (0, 0))
  else
    zb (Nat.sub posH negH) fun baseH =>
    if !Nat.ble baseH Je then (false, (0, 0))
    else
      Yq (QO 26 Yd w2) fun e2e o2 =>
      Yq (QO 26 Yd w3) fun e3e o3 =>
      Yq (QO 26 Yd w4v) fun e4e o4 =>
      Yq (QO 26 Yd w5v) fun e5e o5 =>
      Yq (QO 26 Yd w6v) fun e6e o6 =>
      Yq (QO 26 Yd w7v) fun e7e o7 =>
      Yq (Ks 52 e3e o3 3) fun h3e h3o =>
      Yq (Ks 52 e5e o5 w5) fun h5e h5o =>
      (true,
       FF64 J0_64 (Qf 1 true) (Qg 1 true) (Qh 1 w4 true) (Qi 1 w5 true) (Qj 1 w6 true) (Qk 1 w7 true)
         ZU YR Qs QL Vw true baseH e2e o2 h3e h3o e4e o4 h5e h5o e6e o6 e7e o7)

noncomputable def zdg_hi (w4 w5 w6 w7 : ℕ)
    (ZU YR Yd JF Y4 Qq Qe : ℕ)
    (Pa Qt : List ℕ)
    (b1 : ℕ) (e2 e3 e4 e5 e6 : ℕ × ℕ × ℕ) (c7 : ℕ) :
    Bool × ℕ :=
  let sh7h := Zn64 1 w7 true
  let (w2, p2H, _) := e2
  let (w3, _, p3H) := e3
  let (w4v, p4H, _) := e4
  let (w5v, _, p5H) := e5
  let (w6v, p6H, _) := e6
  zb (zcy 26 sh7h Y4 (VI 26 104 Qt c7)) fun w7v =>
  Yq (zcD Qq Qe b1) fun s10 s11 =>
  zb (Nat.add (Nat.add (Nat.mul origin s10) s11) s10) fun pre1H =>
  zb (Nat.add Yc (Nat.add (Nat.mul 420 pre1H) (Nat.add (Nat.mul 140 p3H) (Nat.mul 84 p5H)))) fun posH =>
  zb (Nat.add (Nat.mul 210 p2H) (Nat.add (Nat.mul 105 p4H) (Nat.mul 70 p6H))) fun negH =>
  if !Nat.ble negH posH then (false, 0)
  else
    zb (Nat.sub posH negH) fun baseH =>
    if !Nat.ble baseH Je then (false, 0)
    else
      Yq (QO 26 Yd w2) fun e2e o2 =>
      Yq (QO 26 Yd w3) fun e3e o3 =>
      Yq (QO 26 Yd w4v) fun e4e o4 =>
      Yq (QO 26 Yd w5v) fun e5e o5 =>
      Yq (QO 26 Yd w6v) fun e6e o6 =>
      Yq (QO 26 Yd w7v) fun e7e o7 =>
      Yq (Ks 52 e3e o3 3) fun h3e h3o =>
      Yq (Ks 52 e5e o5 w5) fun h5e h5o =>
      (true,
       FG64 J0_64 (Qf 1 true) (Qg 1 true) (Qh 1 w4 true) (Qi 1 w5 true) (Qj 1 w6 true) (Qk 1 w7 true)
         ZU YR JF Pa true baseH e2e o2 h3e h3o e4e o4 h5e h5o e6e o6 e7e o7)


end GridCheck64

end
