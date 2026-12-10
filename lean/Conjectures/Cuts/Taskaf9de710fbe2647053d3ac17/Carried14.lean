import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried13

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace GridCheck
open Finset Words ShiftPack AtomTuples BinTransfer CoarseShort Center Grid NodeBase ReqVecs BaseSieve BitCore ScalarGuard OuterKronecker Edges LogShort RegTable

set_option maxHeartbeats 1200000 in
noncomputable def zeC {Jb w4 w5 w6 w7 B0 Y0 ZU Kq Qs QL:ℕ} {idxM:List ℕ}
    (zbN:1 ≤ Jb) (hw4:4 ≤ w4) (hw5:5 ≤ w5) (hw6:6 ≤ w6) (hw7:7 ≤ w7)
    (I9:Y0 < 2^69) (zr:Bool)
    (honesB0:ZU = Nat.mul (zm 52 (2*60160+8)) B0)
    (hmaskN:Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1)
    (hmask2:Qs = Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hmask104:QL = Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 60160)) 1)
    (hidxM:idxM = JG 17 52)
    {f2 f3 f4 f5 f6 f7:ℕ → ℕ}
    (hf_neg:∀ p < 4*60160+16,210*f2 p+105*f4 p+70*f6 p < B0)
    (hf_t:∀ p < 4*60160+16,(2*60160)*(2*(B0+(140*f3 p+84*f5 p+60*f7 p))) < 2^52)
    (hf_sw:∀ p < 4*60160+16,
      2*(Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
           Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p) < 2^52)
    (hdw_lo:∀ p < 4*60160,
      Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
      Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p ≤
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(Jb+p))
    (hdw_hi:∀ p < 4*60160,
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(Jb+p) +
      (Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
       Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p) < 2^60) :
    ∃ pf:ℕ → ℕ,
      FF Jb
        (Qf 1 zr) (Qg 1 zr) (Qh 1 w4 zr) (Qi 1 w5 zr) (Qj 1 w6 zr) (Qk 1 w7 zr)
        ZU Kq Qs QL idxM zr Y0
        (word (2^52) (2*60160+8) (fun r =>f2 (2*r))) (word (2^52) (2*60160+8) (fun r =>f2 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f3 (2*r))) (word (2^52) (2*60160+8) (fun r =>f3 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f4 (2*r))) (word (2^52) (2*60160+8) (fun r =>f4 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f5 (2*r))) (word (2^52) (2*60160+8) (fun r =>f5 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f6 (2*r))) (word (2^52) (2*60160+8) (fun r =>f6 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f7 (2*r))) (word (2^52) (2*60160+8) (fun r =>f7 (2*r+1))) =
        (word (2^104) 60160 (fun m =>pf (4*m)),
         word (2^104) 60160 (fun m =>pf (4*m+2))) ∧
      (∀ u < 4*60160,pf u < 2^80) ∧
      (∀ u < 4*60160,
        (pf u:ℤ) = (ZR B0 1 Jb u:ℤ)+(Y0:ℤ) +
          (140*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then (3:ℤ) else -(3:ℤ))+(p:ℤ))*(f3 p:ℤ)) +
           84*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then (w5:ℤ) else -(w5:ℤ))+(p:ℤ))*(f5 p:ℤ)) +
           60*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then (w7:ℤ) else -(w7:ℤ))+(p:ℤ))*(f7 p:ℤ))) -
          (210*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then -(2:ℤ) else (2:ℤ))+(p:ℤ))*(f2 p:ℤ)) +
           105*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then -(w4:ℤ) else (w4:ℤ))+(p:ℤ))*(f4 p:ℤ)) +
           70*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then -(w6:ℤ) else (w6:ℤ))+(p:ℤ))*(f6 p:ℤ)))):=by
  subst honesB0; subst hmaskN; subst hmask2; subst hmask104; subst hidxM
  let d0:ℕ → ℕ:=fun p =>B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p)
  let sw:ℕ → ℕ:=fun p =>Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
                             Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p
  let dw:ℕ → ℕ:=fun p =>if !zr then d0 p*(Jb+p) - sw p else d0 p*(Jb+p)+sw p
  let pf:ℕ → ℕ:=fun u =>Y0 + ∑ p ∈ range (u+1),dw p
  let dE:ℕ → ℕ:=fun r =>d0 (2*r)
  let dO:ℕ → ℕ:=fun r =>if r = 0 then 0 else d0 (2*r - 1)
  let sE:ℕ → ℕ:=fun r =>sw (2*r)
  let sO:ℕ → ℕ:=fun r =>if r = 0 then 0 else sw (2*r - 1)
  let dSum:ℕ → ℕ:=fun r =>dE r+dO r
  let swSum:ℕ → ℕ:=fun r =>sE r+sO r
  let pairDW:ℕ → ℕ:=fun r =>if r = 0 then dw 0 else dw (2*r - 1)+dw (2*r)
  have hd0_half:∀ p < 4*60160+16,(2*60160)*(2*d0 p) < 2^52:=fun p hp =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))) (hf_t p hp)
  have hd0_lt:∀ p < 4*60160+16,d0 p < 2^52:=fun p hp =>by have:=hd0_half p hp; omega
  have hsw_lt:∀ p < 4*60160+16,sw p < 2^52:=fun p hp =>by have:=hf_sw p hp; dsimp only [sw] at *; omega
  have hdSum_t:∀ r < 2*60160,r*dSum r < 2^52 ∧ dSum r < 2^52:=fun r hr =>by
    have hE:(2*60160)*(2*dE r) < 2^52:=hd0_half (2*r) (by omega)
    have hO:(2*60160)*(2*dO r) < 2^52:=by dsimp only [dO]; split_ifs; simp; exact hd0_half (2*r - 1) (by omega)
    have h1:(2*60160)*dSum r < 2^52:=by
      have h2:2*((2*60160)*dSum r) = (2*60160)*(2*dE r)+(2*60160)*(2*dO r):=by dsimp only [dSum]; ring
      omega
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega:r ≤ 2*60160)) h1,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h1⟩
  have hswSum_lt:∀ r < 2*60160,swSum r < 2^52:=fun r hr =>by
    have hE:=hf_sw (2*r) (by omega)
    have hO:2*sO r < 2^52:=by dsimp only [sO]; split_ifs; simp; exact hf_sw (2*r - 1) (by omega)
    dsimp only [swSum,sE,sw] at *; omega
  have hdw_lt60:∀ p < 4*60160,dw p < 2^60:=fun p hp =>by
    have h:=hdw_hi p hp; dsimp only [dw,d0,sw] at *; cases zr <;> simp <;> omega
  have hpf_lt80:∀ u < 4*60160,pf u < 2^80:=fun u hu =>by
    have ZM:∑ p ∈ range (u+1),dw p ≤ (u+1)*2^60:=by
      calc _ ≤ ∑ _p ∈ range (u+1),2^60:=Finset.sum_le_sum fun p hp =>(hdw_lt60 p (by have:=Finset.mem_range.mp hp; omega)).le
        _ = (u+1)*2^60:=by simp
    dsimp only [pf]; exact lt_of_le_of_lt (Nat.add_le_add I9.le (ZM.trans (Nat.mul_le_mul_right _ (by omega:u+1 ≤ 4*60160)))) (by decide +kernel)
  have hpf_lt104:∀ u < 4*60160,pf u < 2^104:=fun u hu =>(hpf_lt80 u hu).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hpair_eq:∀ r < 2*60160,
      (if !zr then (dSum r*(Jb - 1)+dE r+2*(r*dSum r)) - swSum r
       else (dSum r*(Jb - 1)+dE r+2*(r*dSum r))+swSum r) = pairDW r:=fun r hr =>by
    by_cases h0:r = 0
    · subst h0
      have hB:dSum 0*(Jb - 1)+dE 0+2*(0*dSum 0) = d0 0*(Jb+0):=by
        dsimp only [dSum,dE,dO]; simp only [↓reduceIte,Nat.add_zero,Nat.zero_mul,Nat.mul_zero]
        have:Jb = (Jb - 1)+1:=by omega
        conv_rhs =>rw [this]; rw [Nat.mul_add,Nat.mul_one]
      have hS:swSum 0 = sw 0:=by dsimp only [swSum,sE,sO]; simp
      dsimp only [pairDW,dw]; rw [if_pos rfl,hB,hS]
    · have hB:dSum r*(Jb - 1)+dE r+2*(r*dSum r) = d0 (2*r - 1)*(Jb+(2*r - 1))+d0 (2*r)*(Jb+2*r):=by
        dsimp only [dSum,dE,dO]; rw [if_neg h0]; zify [zbN,show 1 ≤ 2*r by omega]; ring
      have hS:swSum r = sw (2*r - 1)+sw (2*r):=by dsimp only [swSum,sE,sO]; rw [if_neg h0]; ring
      have hlo1:sw (2*r - 1) ≤ d0 (2*r - 1)*(Jb+(2*r - 1)):=hdw_lo (2*r - 1) (by omega)
      have hlo2:sw (2*r) ≤ d0 (2*r)*(Jb+2*r):=hdw_lo (2*r) (by omega)
      dsimp only [pairDW,dw]; rw [if_neg h0,hB,hS]; cases zr <;> simp <;> omega
  have hsum_pair:∀ k,∑ r ∈ range (k+1),pairDW r = ∑ p ∈ range (2*k+1),dw p:=by
    intro k; induction k with
    | zero =>simp [pairDW]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,show 2*(k+1)+1 = (2*k+1)+2 by omega,
        Finset.sum_range_succ (n:=(2*k+1)+1),Finset.sum_range_succ (n:=2*k+1)]
      dsimp only [pairDW]; rw [if_neg (by omega),show 2*(k+1) - 1 = 2*k+1 by omega]; ring
  have hmask_tr (g:ℕ → ℕ) (hg:∀ r < 2*60160+8,g r < 2^52) :
      Nat.land (word (2^52) (2*60160+8) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1) =
        word (2^52) (2*60160) g:=by
    rw [K5 g hg]; exact zT fun r hr =>by rw [if_pos (by omega)]
  have hmask_shl (g:ℕ → ℕ) (hg:∀ r < 2*60160+8,g r < 2^52) :
      Nat.land (Nat.shiftLeft (word (2^52) (2*60160+8) g) 52) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1) =
        word (2^52) (2*60160) (fun r =>if r = 0 then 0 else g (r - 1)):=by
    have hsh1:Nat.shiftLeft (word (2^52) (2*60160+8) g) 52 =
        word (2^52) (1+(2*60160+8)) (fun r =>if r < 1 then 0 else g (r - 1)):=by
      simpa only [Zh,Nat.mul_one] using Ft (w:=52) (L:=2*60160+8) (k:=1) g
    rw [hsh1,K5 _ (fun r hr =>by split_ifs with h; exact Nat.two_pow_pos 52; exact hg (r - 1) (by omega))]
    exact zT fun r hr =>by by_cases h0:r = 0; subst h0; simp; rw [if_pos (by omega),if_neg (by omega),if_neg h0]
  have hmulIdx:Fg 17 (JG 17 52) (word (2^52) (2*60160) dSum) =
      word (2^52) (2*60160) (fun r =>r*dSum r):=by
    rw [Z9 (by decide:2*60160 ≤ 2^17),zfF (by decide) _ (fun r _ =>by split_ifs with h; exact (hdSum_t r h).2; exact Nat.two_pow_pos _)]
    have hc:word (2^52) (2^17) (fun r =>r*(if r < 2*60160 then dSum r else 0)) =
        word (2^52) (2^17) (fun r =>if r < 2*60160 then r*dSum r else 0):=zT fun r _ =>by split_ifs <;> simp
    rw [hc,← Z9 (by decide:2*60160 ≤ 2^17)]
  have hmkP (c:ℕ) (hc:c < 2) :
      (if !zr then
         Nat.sub (Nat.add (Nat.add (Nat.mul (word (2^104) 60160 (fun m =>dSum (2*m+c))) (Nat.sub Jb 1))
                   (word (2^104) 60160 (fun m =>dE (2*m+c))))
                   (Nat.mul 2 (word (2^104) 60160 (fun m =>(2*m+c)*dSum (2*m+c)))))
           (word (2^104) 60160 (fun m =>swSum (2*m+c)))
       else
         Nat.add (Nat.add (Nat.add (Nat.mul (word (2^104) 60160 (fun m =>dSum (2*m+c))) (Nat.sub Jb 1))
                   (word (2^104) 60160 (fun m =>dE (2*m+c))))
                   (Nat.mul 2 (word (2^104) 60160 (fun m =>(2*m+c)*dSum (2*m+c)))))
           (word (2^104) 60160 (fun m =>swSum (2*m+c)))) =
      word (2^104) 60160 (fun m =>pairDW (2*m+c)):=by
    simp only [Zg,Zh,ZN,ZQ,Z2]
    rw [Nat.mul_comm 2 (word (2^104) 60160 _),ZQ,Z2]
    have hbaseW:word (2^104) 60160 (fun m =>dSum (2*m+c)*(Jb - 1)+dE (2*m+c)+(2*m+c)*dSum (2*m+c)*2) =
        word (2^104) 60160 (fun m =>dSum (2*m+c)*(Jb - 1)+dE (2*m+c)+2*((2*m+c)*dSum (2*m+c))) :=
      zT fun m _ =>by ring
    rw [hbaseW]
    cases zr
    · simp only [Bool.not_false,↓reduceIte]
      have hle:∀ m < 60160,swSum (2*m+c) ≤ dSum (2*m+c)*(Jb - 1)+dE (2*m+c)+2*((2*m+c)*dSum (2*m+c)):=fun m hm =>by
        set r:=2*m+c; have hr:r < 2*60160:=by omega
        by_cases h0:r = 0
        · rw [h0]; dsimp only [dSum,dE,dO,swSum,sE,sO]; simp
          have h1:=hdw_lo 0 (by omega); have hJ:d0 0*(Jb - 1)+d0 0 = d0 0*Jb:=by zify [zbN]; ring
          rw [hJ]; dsimp only [d0,sw] at *; omega
        · have hB:dSum r*(Jb - 1)+dE r+2*(r*dSum r) = d0 (2*r - 1)*(Jb+(2*r - 1))+d0 (2*r)*(Jb+2*r):=by
            dsimp only [dSum,dE,dO]; rw [if_neg h0]; zify [zbN,show 1 ≤ 2*r by omega]; ring
          have hS:swSum r = sw (2*r - 1)+sw (2*r):=by dsimp only [swSum,sE,sO]; rw [if_neg h0]; ring
          have h1:=hdw_lo (2*r - 1) (by omega); have h2:=hdw_lo (2*r) (by omega)
          rw [hB,hS]; dsimp only [d0,sw] at *; omega
      rw [J4 _ _ _ _ hle]
      exact zT fun m hm =>by simpa only [Bool.not_false,↓reduceIte] using hpair_eq (2*m+c) (by omega)
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]; rw [Z2]
      exact zT fun m hm =>by simpa only [Bool.not_true,Bool.false_eq_true,↓reduceIte] using hpair_eq (2*m+c) (by omega)
  refine ⟨pf,?_,hpf_lt80,?_⟩
  · unfold FF; simp only [Kg,bindN_eq]
    rw [za7 (by decide) _ _ _ _ _ _ (fun r hr =>by have:=hf_neg (2*r) (by omega); omega),
        za7 (by decide) _ _ _ _ _ _ (fun r hr =>by have:=hf_neg (2*r+1) (by omega); omega)]
    dsimp only
    rw [hmask_tr _ (fun r hr =>hd0_lt (2*r) (by omega)),hmask_shl _ (fun r hr =>hd0_lt (2*r+1) (by omega)),
        hmask_tr _ (fun r hr =>hsw_lt (2*r) (by omega)),hmask_shl _ (fun r hr =>hsw_lt (2*r+1) (by omega))]
    have hdO_c:(fun r =>if r = 0 then 0 else d0 (2*(r - 1)+1)) = dO:=funext fun r =>by dsimp only [dO]; split_ifs; rfl; exact congrArg d0 (by omega)
    have hsO_c:(fun r =>if r = 0 then 0 else sw (2*(r - 1)+1)) = sO:=funext fun r =>by dsimp only [sO]; split_ifs; rfl; exact congrArg sw (by omega)
    have hwdSum:Nat.add (word (2^52) (2*60160) (fun r =>d0 (2*r))) (word (2^52) (2*60160) dO) = word (2^52) (2*60160) dSum:=by rw [Zg,Z2]
    have hwswSum:Nat.add (word (2^52) (2*60160) (fun r =>sw (2*r))) (word (2^52) (2*60160) sO) = word (2^52) (2*60160) swSum:=by rw [Zg,Z2]
    have hwdE:word (2^52) (2*60160) (fun r =>d0 (2*r)) = word (2^52) (2*60160) dE:=rfl
    rw [hdO_c,hsO_c,hwdSum,hwswSum,hwdE,hmulIdx]
    have hsp:=fun (g:ℕ → ℕ) (hg:∀ r < 2*60160,g r < 2^52) =>
      ER (W:=52) (W2:=104) (M:=60160) (by decide) (by decide) rfl g hg
    rw [hsp dSum (fun r hr =>(hdSum_t r hr).2),hsp dE (fun r hr =>hd0_lt (2*r) (by omega)),
        hsp swSum hswSum_lt,hsp (fun r =>r*dSum r) (fun r hr =>(hdSum_t r hr).1)]
    dsimp only
    have h0:=hmkP 0 (by decide); have h1:=hmkP 1 (by decide); simp only [Nat.add_zero] at h0
    have hblk_sum:Nat.add (word (2^104) 60160 (fun m =>pairDW (2*m))) (word (2^104) 60160 (fun m =>pairDW (2*m+1))) =
        word (2^104) 60160 (fun m =>pairDW (2*m)+pairDW (2*m+1)):=by rw [Zg,Z2]
    rw [h0,h1,hblk_sum]
    have hblk_add:=zcJ (by decide:1 ≤ 60160) (w:=104) (fun m =>pairDW (2*m)+pairDW (2*m+1)) Y0
    have hsum_blk:∀ k,∑ m ∈ range k,(pairDW (2*m)+pairDW (2*m+1)) = ∑ r ∈ range (2*k),pairDW r:=by
      intro k; induction k with
      | zero =>simp
      | succ k ih =>rw [Finset.sum_range_succ,ih,show 2*(k+1) = 2*k+2 by omega,Finset.sum_range_succ,Finset.sum_range_succ]; ring
    have hsum_with_base:∀ m < 60160,
        ∑ t ∈ range (m+1),(if t = 0 then (pairDW 0+pairDW 1)+Y0 else pairDW (2*t)+pairDW (2*t+1)) = pf (4*m+2):=by
      intro m hm
      rw [show m+1 = 1+m by omega,Finset.sum_range_add,Finset.sum_range_one,if_pos rfl]
      have hrest:∑ x ∈ range m,(if 1+x = 0 then (pairDW 0+pairDW 1)+Y0 else pairDW (2*(1+x))+pairDW (2*(1+x)+1)) =
          ∑ x ∈ range m,(pairDW (2*(1+x))+pairDW (2*(1+x)+1)):=Finset.sum_congr rfl fun x _ =>by rw [if_neg (by omega)]
      rw [hrest]; have hfull:=hsum_blk (m+1); rw [show m+1 = 1+m by omega,Finset.sum_range_add,Finset.sum_range_one] at hfull
      dsimp only [pf]; have hp:=hsum_pair (2*m+1)
      rw [show 2*(2*m+1)+1 = 4*m+2+1 by omega,show 2*m+1+1 = 2*(1+m) by omega] at hp; rw [← hp,← hfull]; ring
    have Fd:∑ t ∈ range 60160,(if t = 0 then (pairDW 0+pairDW 1)+Y0 else pairDW (2*t)+pairDW (2*t+1)) < 2^104 - 1:=by
      rw [show (60160:ℕ) = 60159+1 by decide,hsum_with_base 60159 (by decide)]
      exact lt_trans (hpf_lt80 (4*60159+2) (by decide)) (by decide +kernel)
    have hp2W:Words.prefixW 104 60160 (Nat.add (word (2^104) 60160 (fun m =>pairDW (2*m)+pairDW (2*m+1))) Y0) =
        word (2^104) 60160 (fun m =>pf (4*m+2)):=by
      rw [hblk_add,zaZ (by decide) _ Fd]; exact zT fun m hm =>hsum_with_base m hm
    rw [hp2W]
    have hprevW:Nat.add (Nat.land (Nat.shiftLeft (word (2^104) 60160 (fun m =>pf (4*m+2))) 104)
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 60160)) 1)) Y0 =
        word (2^104) 60160 (fun m =>if m = 0 then Y0 else pf (4*(m - 1)+2)):=by
      have hsh1:Nat.shiftLeft (word (2^104) 60160 (fun m =>pf (4*m+2))) 104 =
          word (2^104) (1+60160) (fun m =>if m < 1 then 0 else pf (4*(m - 1)+2)):=by
        simpa only [Zh,Nat.mul_one] using Ft (w:=104) (L:=60160) (k:=1) (fun m =>pf (4*m+2))
      rw [hsh1,K5 _ (fun m hm =>by split_ifs with h; exact Nat.two_pow_pos _; exact hpf_lt104 _ (by omega)),zcJ (by decide:1 ≤ 60160)]
      exact zT fun m hm =>by by_cases h0:m = 0; subst h0; simp; rw [if_neg h0,if_pos (by omega),if_neg (by omega),if_neg h0]
    rw [hprevW,Zg,Z2,Prod.mk.injEq]
    refine ⟨?_,rfl⟩
    refine zT fun m hm =>?_
    dsimp only [pf]; by_cases h0:m = 0
    · subst h0; simp [pairDW]
    · rw [if_neg h0,show 4*(m - 1)+2+1 = 4*m - 1 by omega]
      dsimp only [pairDW]; rw [if_neg (by omega),show 2*(2*m) = 4*m by omega,show 4*m+1 = (4*m - 1)+2 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,show 4*m - 1+1 = 4*m by omega]; ring
  · intro u hu
    dsimp only [pf,ZR]; push_cast
    have hterm:∀ p ∈ range (u+1),(dw p:ℤ) =
        (B0:ℤ)*((Jb:ℤ)+(p:ℤ)) +
        (140*(((Jb:ℤ)+(if zr then (3:ℤ) else -(3:ℤ))+(p:ℤ))*(f3 p:ℤ)) +
         84*(((Jb:ℤ)+(if zr then (w5:ℤ) else -(w5:ℤ))+(p:ℤ))*(f5 p:ℤ)) +
         60*(((Jb:ℤ)+(if zr then (w7:ℤ) else -(w7:ℤ))+(p:ℤ))*(f7 p:ℤ))) -
        (210*(((Jb:ℤ)+(if zr then -(2:ℤ) else (2:ℤ))+(p:ℤ))*(f2 p:ℤ)) +
         105*(((Jb:ℤ)+(if zr then -(w4:ℤ) else (w4:ℤ))+(p:ℤ))*(f4 p:ℤ)) +
         70*(((Jb:ℤ)+(if zr then -(w6:ℤ) else (w6:ℤ))+(p:ℤ))*(f6 p:ℤ))):=fun p hp =>by
      have hp':p < 4*60160:=by have:=Finset.mem_range.mp hp; omega
      have h:=zex (s:=1) (B0:=B0) (by decide) (by decide) hw4 hw5 hw6 hw7 zr p (f2 p) (f3 p) (f4 p) (f5 p) (f6 p) (f7 p)
        (by have:=hf_neg p (by omega); omega) (by simpa [Nat.one_mul] using hdw_lo p hp')
      dsimp only [dw,d0,sw,rOf] at h ⊢; simp only [Nat.one_mul,Nat.cast_zero,sub_zero,Nat.cast_one,mul_one,one_mul] at h
      push_cast at h ⊢; linarith only [h]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Nat.one_mul,Nat.cast_one,one_mul]; ring
noncomputable def zny {Jb B0 ZU Kq Qs QL:ℕ} {idxM:List ℕ}
    (zbN:1 ≤ Jb) (zbI:0 < B0) (zbJ:(2*60160)*(2*B0) < 2^52)
    (zbH:B0*(Jb+4*60160) < 2^60)
    (honesB0:ZU = Nat.mul (zm 52 (2*60160+8)) B0)
    (hmaskN:Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1)
    (hmask2:Qs = Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hmask104:QL = Nat.sub (Nat.shiftLeft 1 (Nat.mul 104 60160)) 1)
    (hidxM:idxM = JG 17 52) :
    FF Jb (Qf 1 false) (Qg 1 false) (Qh 1 4 false) (Qi 1 5 false) (Qj 1 6 false) (Qk 1 7 false)
      ZU Kq Qs QL idxM false 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      (word (2^104) 60160 (fun m =>ZR B0 1 Jb (4*m)),
       word (2^104) 60160 (fun m =>ZR B0 1 Jb (4*m+2))):=by
  have JD:(0:ℕ) = word (2^52) (2*60160+8) (fun _ =>0):=by simp [word]
  obtain ⟨pf,hpfW,_,hpfZ⟩:=zeC (Jb:=Jb) (w4:=4) (w5:=5) (w6:=6) (w7:=7) (B0:=B0) (Y0:=0)
    zbN le_rfl le_rfl le_rfl le_rfl (by decide +kernel) false honesB0 hmaskN hmask2 hmask104 hidxM
    (f2:=fun _ =>0) (f3:=fun _ =>0) (f4:=fun _ =>0) (f5:=fun _ =>0) (f6:=fun _ =>0) (f7:=fun _ =>0)
    (fun _ _ =>by simpa using zbI) (fun _ _ =>by simpa using zbJ) (fun _ _ =>by simp)
    (fun _ _ =>by simp) (fun p hp =>by simp; exact lt_of_le_of_lt (Nat.mul_le_mul_left B0 (Nat.add_le_add_left hp.le Jb)) zbH)
  rw [← JD] at hpfW
  have hpf_eq:∀ u < 4*60160,pf u = ZR B0 1 Jb u:=fun u hu =>by have hz:=hpfZ u hu; simp at hz; exact_mod_cast hz
  rw [hpfW,Prod.mk.injEq]
  exact ⟨zT fun m hm =>hpf_eq (4*m) (by omega),
         zT fun m hm =>hpf_eq (4*m+2) (by omega)⟩
noncomputable def FG (Jb c2 c3 c4 c5 c6 c7:ℕ)
    (ZU YR JF:ℕ) (Pa:List ℕ)
    (zr:Bool) (Y0:ℕ)
    (e2 o2 e3 o3 e4 o4 e5 o5 e6 o6 e7 o7:ℕ):ℕ :=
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
  zb (Fg 16 Pa dQuad) fun t =>
  zb (Nat.add (Nat.add (Nat.mul dQuad (Nat.sub Jb 3)) dOff) (Nat.mul 4 t)) fun base =>
  zb (if !zr then Nat.sub base swQuad else Nat.add base swQuad) fun qdw =>
  Words.prefixW 104 60160 (Nat.add qdw Y0)
noncomputable def zft {M:ℕ} (g:ℕ → ℕ) (hg:∀ r < 2*M+1,g r < 2^52) :
    Nat.land (word (2^52) (2*M+1) g) (Nat.mul (zm 104 M) (Nat.sub (Nat.shiftLeft 1 52) 1)) =
      word (2^104) M (fun q =>g (2*q)):=by
  have VP:Nat.mul (zm 104 M) (Nat.sub (Nat.shiftLeft 1 52) 1) = word (2^104) M (fun _ =>2^52 - 1):=by
    rw [Zh,ZN,ZP,Nat.one_shiftLeft,QG 104 M (by decide),ZQ]
    exact zT fun _ _ =>Nat.one_mul _
  have hmask_lt:word (2^104) M (fun _ =>2^52 - 1) < 2^(104*M):=by
    rw [pow_mul]; exact QD (2^104) M _ (Nat.two_pow_pos 104) (fun _ _ =>(Nat.sub_lt (Nat.two_pow_pos 52) (by decide)).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hsplit:word (2^52) (2*M+1) g = word (2^52) (2*M) g+2^(104*M)*g (2*M):=by
    rw [Words.split (2^52) (2*M) 1,← pow_mul,show 52*(2*M) = 104*M by ring]
    simp only [word,Finset.sum_range_one,pow_zero,Nat.mul_one,Nat.add_zero]
  have hdrop:(word (2^52) (2*M) g+2^(104*M)*g (2*M)) &&& word (2^104) M (fun _ =>2^52 - 1) =
      word (2^52) (2*M) g &&& word (2^104) M (fun _ =>2^52 - 1):=by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and,Nat.testBit_and]
    by_cases hj:j < 104*M
    · have YW:(word (2^52) (2*M) g+2^(104*M)*g (2*M))/2^j =
          word (2^52) (2*M) g/2^j+2^(104*M - j)*g (2*M):=by
        have hp:2^(104*M) = 2^j*2^(104*M - j):=by rw [← pow_add,Nat.add_sub_cancel' (by omega)]
        rw [hp,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      have hev:2 ∣ 2^(104*M - j)*g (2*M) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have htb:(word (2^52) (2*M) g+2^(104*M)*g (2*M)).testBit j = (word (2^52) (2*M) g).testBit j:=by
        simp only [Nat.testBit,Nat.shiftRight_eq_div_pow,YW,Nat.and_comm 1,Nat.and_one_is_mod]
        obtain ⟨c,hc⟩:=hev; rw [hc,Nat.add_mul_mod_self_left]
      rw [htb]
    · have h0:(word (2^104) M (fun _ =>2^52 - 1)).testBit j = false :=
        Nat.testBit_eq_false_of_lt (hmask_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0,Bool.and_false,Bool.and_false]
  rw [Qy,VP,hsplit,hdrop]
  have hsp:=(ER (W:=52) (W2:=104) (M:=M) (by decide) (by decide) rfl g (fun r hr =>hg r (by omega)))
  have h1:=congrArg Prod.fst hsp
  unfold QO at h1; simp only [bindN_eq,Qy,VP] at h1
  exact h1
set_option maxHeartbeats 1400000 in
noncomputable def zeD {Jb w4 w5 w6 w7 B0 Y0 ZU Kq JF:ℕ} {idxM:List ℕ}
    (zdx:3 ≤ Jb) (hw4:4 ≤ w4) (hw5:5 ≤ w5) (hw6:6 ≤ w6) (hw7:7 ≤ w7)
    (I9:Y0 < 2^69) (zr:Bool)
    (honesB0:ZU = Nat.mul (zm 52 (2*60160+8)) B0)
    (hmaskN:Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1)
    (hmaskEv:JF = Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hidxM:idxM = JG 16 104)
    {f2 f3 f4 f5 f6 f7:ℕ → ℕ}
    (hf_neg:∀ p < 4*60160+16,210*f2 p+105*f4 p+70*f6 p < B0)
    (hf_t:∀ p < 4*60160+16,60160*(4*(B0+(140*f3 p+84*f5 p+60*f7 p))) < 2^52)
    (hf_sw:∀ p < 4*60160+16,
      4*(Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
           Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p) < 2^52)
    (hdw_lo:∀ p < 4*60160,
      Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
      Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p ≤
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(Jb+p))
    (hdw_hi:∀ p < 4*60160,
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(Jb+p) +
      (Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
       Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p) < 2^60) :
    ∃ pf:ℕ → ℕ,
      FG Jb
        (Qf 1 zr) (Qg 1 zr) (Qh 1 w4 zr) (Qi 1 w5 zr) (Qj 1 w6 zr) (Qk 1 w7 zr)
        ZU Kq JF idxM zr Y0
        (word (2^52) (2*60160+8) (fun r =>f2 (2*r))) (word (2^52) (2*60160+8) (fun r =>f2 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f3 (2*r))) (word (2^52) (2*60160+8) (fun r =>f3 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f4 (2*r))) (word (2^52) (2*60160+8) (fun r =>f4 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f5 (2*r))) (word (2^52) (2*60160+8) (fun r =>f5 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f6 (2*r))) (word (2^52) (2*60160+8) (fun r =>f6 (2*r+1)))
        (word (2^52) (2*60160+8) (fun r =>f7 (2*r))) (word (2^52) (2*60160+8) (fun r =>f7 (2*r+1))) =
        word (2^104) 60160 (fun q =>pf (4*q)) ∧
      (∀ u < 4*60160,pf u < 2^80) ∧
      (∀ u < 4*60160,
        (pf u:ℤ) = (ZR B0 1 Jb u:ℤ)+(Y0:ℤ) +
          (140*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then (3:ℤ) else -(3:ℤ))+(p:ℤ))*(f3 p:ℤ)) +
           84*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then (w5:ℤ) else -(w5:ℤ))+(p:ℤ))*(f5 p:ℤ)) +
           60*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then (w7:ℤ) else -(w7:ℤ))+(p:ℤ))*(f7 p:ℤ))) -
          (210*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then -(2:ℤ) else (2:ℤ))+(p:ℤ))*(f2 p:ℤ)) +
           105*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then -(w4:ℤ) else (w4:ℤ))+(p:ℤ))*(f4 p:ℤ)) +
           70*(∑ p ∈ range (u+1),((Jb:ℤ)+(if zr then -(w6:ℤ) else (w6:ℤ))+(p:ℤ))*(f6 p:ℤ)))):=by
  subst honesB0; subst hmaskN; subst hmaskEv; subst hidxM
  let d0:ℕ → ℕ:=fun p =>B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p)
  let sw:ℕ → ℕ:=fun p =>Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
                             Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p
  let dw:ℕ → ℕ:=fun p =>if !zr then d0 p*(Jb+p) - sw p else d0 p*(Jb+p)+sw p
  let pf:ℕ → ℕ:=fun u =>Y0 + ∑ p ∈ range (u+1),dw p
  let dE:ℕ → ℕ:=fun r =>d0 (2*r)
  let dO:ℕ → ℕ:=fun r =>if r = 0 then 0 else d0 (2*r - 1)
  let sE:ℕ → ℕ:=fun r =>sw (2*r)
  let sO:ℕ → ℕ:=fun r =>if r = 0 then 0 else sw (2*r - 1)
  let dSum2:ℕ → ℕ:=fun r =>dE r+dO r
  let sSum2:ℕ → ℕ:=fun r =>sE r+sO r
  let dQ:ℕ → ℕ:=fun q =>if q = 0 then d0 0 else d0 (4*q - 3)+d0 (4*q - 2)+d0 (4*q - 1)+d0 (4*q)
  let dOff:ℕ → ℕ:=fun q =>if q = 0 then 3*d0 0 else 3*d0 (4*q)+2*d0 (4*q - 1)+d0 (4*q - 2)
  let swQ:ℕ → ℕ:=fun q =>if q = 0 then sw 0 else sw (4*q - 3)+sw (4*q - 2)+sw (4*q - 1)+sw (4*q)
  let quadDW:ℕ → ℕ:=fun q =>if q = 0 then dw 0 else dw (4*q - 3)+dw (4*q - 2)+dw (4*q - 1)+dw (4*q)
  have Kk:∀ p < 4*60160+16,60160*(4*d0 p) < 2^52:=fun p hp =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))) (hf_t p hp)
  have hd0_lt:∀ p < 4*60160+16,d0 p < 2^52:=fun p hp =>by have:=Kk p hp; omega
  have hsw_lt:∀ p < 4*60160+16,sw p < 2^52:=fun p hp =>by have:=hf_sw p hp; dsimp only [sw] at *; omega
  have hd0_small:∀ p < 4*60160+16,6*d0 p < 2^52:=fun p hp =>by have:=Kk p hp; omega
  have hdw_lt60:∀ p < 4*60160,dw p < 2^60:=fun p hp =>by
    have h:=hdw_hi p hp; dsimp only [dw,d0,sw] at *; cases zr <;> simp <;> omega
  have hpf_lt80:∀ u < 4*60160,pf u < 2^80:=fun u hu =>by
    have ZM:∑ p ∈ range (u+1),dw p ≤ (u+1)*2^60:=by
      calc _ ≤ ∑ _p ∈ range (u+1),2^60:=Finset.sum_le_sum fun p hp =>(hdw_lt60 p (by have:=Finset.mem_range.mp hp; omega)).le
        _ = (u+1)*2^60:=by simp
    dsimp only [pf]; exact lt_of_le_of_lt (Nat.add_le_add I9.le (ZM.trans (Nat.mul_le_mul_right _ (by omega:u+1 ≤ 4*60160)))) (by decide +kernel)
  have hdQ_lt:∀ q < 60160,q*dQ q < 2^52 ∧ dQ q < 2^104:=fun q hq =>by
    have h1:60160*dQ q < 2^52:=by
      dsimp only [dQ]; split_ifs with h0
      · have:=Kk 0 (by decide); omega
      · have a:=Kk (4*q - 3) (by omega); have b:=Kk (4*q - 2) (by omega)
        have c:=Kk (4*q - 1) (by omega); have d:=Kk (4*q) (by omega); omega
    have h2:q*dQ q ≤ 60160*dQ q:=Nat.mul_le_mul_right _ (by omega)
    exact ⟨lt_of_le_of_lt h2 h1,lt_of_lt_of_le (by omega:dQ q < 2^52) (Nat.pow_le_pow_right (by decide) (by decide))⟩
  have hquad_base:∀ q < 60160,
      dQ q*(Jb - 3)+dOff q+4*(q*dQ q) =
        if q = 0 then d0 0*Jb
        else d0 (4*q - 3)*(Jb+(4*q - 3))+d0 (4*q - 2)*(Jb+(4*q - 2)) +
             d0 (4*q - 1)*(Jb+(4*q - 1))+d0 (4*q)*(Jb+4*q):=fun q hq =>by
    by_cases h0:q = 0
    · subst h0; dsimp only [dQ,dOff]; simp only [↓reduceIte,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
      zify [zdx]; ring
    · dsimp only [dQ,dOff]; simp only [if_neg h0]
      zify [zdx,show 3 ≤ 4*q by omega,show 2 ≤ 4*q by omega,show 1 ≤ 4*q by omega]; ring
  have hquad_le:∀ q < 60160,swQ q ≤ dQ q*(Jb - 3)+dOff q+4*(q*dQ q):=fun q hq =>by
    rw [hquad_base q hq]; by_cases h0:q = 0
    · subst h0; dsimp only [swQ]; simp only [↓reduceIte]; have:=hdw_lo 0 (by decide); dsimp only [d0,sw] at *; omega
    · dsimp only [swQ]; simp only [if_neg h0]
      have h1:=hdw_lo (4*q - 3) (by omega); have h2:=hdw_lo (4*q - 2) (by omega)
      have h3:=hdw_lo (4*q - 1) (by omega); have h4:=hdw_lo (4*q) (by omega)
      dsimp only [d0,sw] at *; omega
  have hquad_eq:∀ q < 60160,
      (if !zr then (dQ q*(Jb - 3)+dOff q+4*(q*dQ q)) - swQ q
       else (dQ q*(Jb - 3)+dOff q+4*(q*dQ q))+swQ q) = quadDW q:=fun q hq =>by
    rw [hquad_base q hq]; by_cases h0:q = 0
    · subst h0; dsimp only [quadDW,swQ,dw]; simp
    · dsimp only [quadDW,swQ,dw]; simp only [if_neg h0]
      have h1:=hdw_lo (4*q - 3) (by omega); have h2:=hdw_lo (4*q - 2) (by omega)
      have h3:=hdw_lo (4*q - 1) (by omega); have h4:=hdw_lo (4*q) (by omega)
      dsimp only [d0,sw] at *; cases zr <;> simp <;> omega
  have hsum_quad:∀ q,∑ t ∈ range (q+1),quadDW t = ∑ p ∈ range (4*q+1),dw p:=by
    intro q; induction q with
    | zero =>simp [quadDW]
    | succ q ih =>
      rw [Finset.sum_range_succ,ih]
      conv_rhs =>rw [show 4*(q+1)+1 = (4*q+1)+1+1+1+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
      dsimp only [quadDW]; rw [if_neg (by omega),show 4*(q+1) - 3 = 4*q+1 by omega,
        show 4*(q+1) - 2 = 4*q+1+1 by omega,show 4*(q+1) - 1 = 4*q+1+1+1 by omega,
        show 4*(q+1) = 4*q+1+1+1+1 by omega]; ring
  have hmask_tr (g:ℕ → ℕ) (hg:∀ r < 2*60160+8,g r < 2^52) :
      Nat.land (word (2^52) (2*60160+8) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1) =
        word (2^52) (2*60160) g:=by
    rw [K5 g hg]; exact zT fun r hr =>by rw [if_pos (by omega)]
  have hmask_shl (g:ℕ → ℕ) (hg:∀ r < 2*60160+8,g r < 2^52) :
      Nat.land (Nat.shiftLeft (word (2^52) (2*60160+8) g) 52) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1) =
        word (2^52) (2*60160) (fun r =>if r = 0 then 0 else g (r - 1)):=by
    have hsh1:Nat.shiftLeft (word (2^52) (2*60160+8) g) 52 =
        word (2^52) (1+(2*60160+8)) (fun r =>if r < 1 then 0 else g (r - 1)):=by
      simpa only [Zh,Nat.mul_one] using Ft (w:=52) (L:=2*60160+8) (k:=1) g
    rw [hsh1,K5 _ (fun r hr =>by split_ifs with h; exact Nat.two_pow_pos 52; exact hg (r - 1) (by omega))]
    exact zT fun r hr =>by by_cases h0:r = 0; subst h0; simp; rw [if_pos (by omega),if_neg (by omega),if_neg h0]
  have hshl1_add (g h:ℕ → ℕ) :
      Nat.add (word (2^52) (2*60160) g) (Nat.shiftLeft (word (2^52) (2*60160) h) 52) =
        word (2^52) (2*60160+1) (fun r =>(if r < 2*60160 then g r else 0)+(if r = 0 then 0 else h (r - 1))):=by
    have hsh1:Nat.shiftLeft (word (2^52) (2*60160) h) 52 =
        word (2^52) (2*60160+1) (fun r =>if r = 0 then 0 else h (r - 1)):=by
      rw [show 2*60160+1 = 1+2*60160 by omega]
      simpa only [Zh,Nat.mul_one,show ∀ r,(r < 1) ↔ (r = 0) by intro r; omega] using
        Ft (w:=52) (L:=2*60160) (k:=1) h
    rw [Zg,hsh1,Z9 (by decide:2*60160 ≤ 2*60160+1),Z2]
  refine ⟨pf,?_,hpf_lt80,?_⟩
  · unfold FG; simp only [Kg,bindN_eq]
    rw [za7 (by decide) _ _ _ _ _ _ (fun r hr =>by have:=hf_neg (2*r) (by omega); omega),
        za7 (by decide) _ _ _ _ _ _ (fun r hr =>by have:=hf_neg (2*r+1) (by omega); omega)]
    dsimp only
    rw [hmask_tr _ (fun r hr =>hd0_lt (2*r) (by omega)),hmask_shl _ (fun r hr =>hd0_lt (2*r+1) (by omega)),
        hmask_tr _ (fun r hr =>hsw_lt (2*r) (by omega)),hmask_shl _ (fun r hr =>hsw_lt (2*r+1) (by omega))]
    have hdO_c:(fun r =>if r = 0 then 0 else d0 (2*(r - 1)+1)) = dO:=funext fun r =>by dsimp only [dO]; split_ifs; rfl; exact congrArg d0 (by omega)
    have hsO_c:(fun r =>if r = 0 then 0 else sw (2*(r - 1)+1)) = sO:=funext fun r =>by dsimp only [sO]; split_ifs; rfl; exact congrArg sw (by omega)
    have hwdSum:Nat.add (word (2^52) (2*60160) (fun r =>d0 (2*r))) (word (2^52) (2*60160) dO) = word (2^52) (2*60160) dSum2:=by rw [Zg,Z2]
    have hwsSum:Nat.add (word (2^52) (2*60160) (fun r =>sw (2*r))) (word (2^52) (2*60160) sO) = word (2^52) (2*60160) sSum2:=by rw [Zg,Z2]
    have hwdE:word (2^52) (2*60160) (fun r =>d0 (2*r)) = word (2^52) (2*60160) dE:=rfl
    rw [hdO_c,hsO_c,hwdSum,hwsSum,hwdE]
    have hdQuadW:Nat.land (Nat.add (word (2^52) (2*60160) dSum2) (Nat.shiftLeft (word (2^52) (2*60160) dSum2) 52))
        (Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1)) = word (2^104) 60160 dQ:=by
      rw [hshl1_add,zft _ (fun r hr =>by
        dsimp only [dSum2,dE,dO]
        have h1:(if r < 2*60160 then d0 (2*r)+(if r = 0 then 0 else d0 (2*r - 1)) else 0) < 2^51:=by
          split_ifs with h1 h2
          · have:=Kk (2*r) (by omega); omega
          · have:=Kk (2*r) (by omega); have:=Kk (2*r - 1) (by omega); omega
          · decide
        have h2:(if r = 0 then 0 else d0 (2*(r - 1))+(if r - 1 = 0 then 0 else d0 (2*(r - 1) - 1))) < 2^51:=by
          split_ifs with h1 h2
          · decide
          · have:=Kk (2*(r - 1)) (by omega); omega
          · have:=Kk (2*(r - 1)) (by omega); have:=Kk (2*(r - 1) - 1) (by omega); omega
        omega)]
      refine zT (b:=2^104) (n:=60160) fun q hq =>?_
      by_cases h0:q = 0
      · subst h0; simp [dQ,dSum2,dE,dO]
      · dsimp only [dQ,dSum2,dE,dO]; rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg h0]
        rw [show 2*(2*q) = 4*q by omega,show 2*(2*q - 1) = 4*q - 2 by omega,show 4*q - 2 - 1 = 4*q - 3 by omega]; ring
    have hdOffW:Nat.land (Nat.add (Nat.add (Nat.mul 2 (word (2^52) (2*60160) dSum2)) (word (2^52) (2*60160) dE))
        (Nat.shiftLeft (word (2^52) (2*60160) dE) 52))
        (Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1)) = word (2^104) 60160 dOff:=by
      have h2s:Nat.add (Nat.mul 2 (word (2^52) (2*60160) dSum2)) (word (2^52) (2*60160) dE) =
          word (2^52) (2*60160) (fun r =>2*dSum2 r+dE r):=by
        rw [Zg,Zh,Nat.mul_comm 2,ZQ,Z2]; exact zT fun r _ =>by ring
      rw [h2s,hshl1_add,zft _ (fun r hr =>by
        dsimp only [dSum2,dE,dO]
        have h1:(if r < 2*60160 then 2*(d0 (2*r)+if r = 0 then 0 else d0 (2*r - 1))+d0 (2*r) else 0) < 2^51:=by
          split_ifs with h1 h2
          · have:=Kk (2*r) (by omega); omega
          · have:=Kk (2*r) (by omega); have:=Kk (2*r - 1) (by omega); omega
          · decide
        have h2:(if r = 0 then 0 else d0 (2*(r - 1))) < 2^51:=by
          split_ifs with h1
          · decide
          · have:=Kk (2*(r - 1)) (by omega); omega
        omega)]
      refine zT (b:=2^104) (n:=60160) fun q hq =>?_
      by_cases h0:q = 0
      · subst h0; simp [dOff,dSum2,dE,dO]; ring
      · dsimp only [dOff,dSum2,dE,dO]; rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg h0]
        rw [show 2*(2*q) = 4*q by omega,show 2*(2*q - 1) = 4*q - 2 by omega]; ring
    have hswQuadW:Nat.land (Nat.add (word (2^52) (2*60160) sSum2) (Nat.shiftLeft (word (2^52) (2*60160) sSum2) 52))
        (Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1)) = word (2^104) 60160 swQ:=by
      rw [hshl1_add,zft _ (fun r hr =>by
        dsimp only [sSum2,sE,sO]
        have h1:(if r < 2*60160 then sw (2*r)+(if r = 0 then 0 else sw (2*r - 1)) else 0) < 2^51:=by
          split_ifs with h1 h2
          · have:=hf_sw (2*r) (by omega); dsimp only [sw] at *; omega
          · have:=hf_sw (2*r) (by omega); have:=hf_sw (2*r - 1) (by omega); dsimp only [sw] at *; omega
          · decide
        have h2:(if r = 0 then 0 else sw (2*(r - 1))+(if r - 1 = 0 then 0 else sw (2*(r - 1) - 1))) < 2^51:=by
          split_ifs with h1 h2
          · decide
          · have:=hf_sw (2*(r - 1)) (by omega); dsimp only [sw] at *; omega
          · have:=hf_sw (2*(r - 1)) (by omega); have:=hf_sw (2*(r - 1) - 1) (by omega); dsimp only [sw] at *; omega
        omega)]
      refine zT (b:=2^104) (n:=60160) fun q hq =>?_
      by_cases h0:q = 0
      · subst h0; simp [swQ,sSum2,sE,sO]
      · dsimp only [swQ,sSum2,sE,sO]; rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg h0]
        rw [show 2*(2*q) = 4*q by omega,show 2*(2*q - 1) = 4*q - 2 by omega,show 4*q - 2 - 1 = 4*q - 3 by omega]; ring
    have hmulIdx:Fg 16 (JG 16 104) (word (2^104) 60160 dQ) =
        word (2^104) 60160 (fun q =>q*dQ q):=by
      rw [Z9 (by decide:60160 ≤ 2^16),zfF (by decide) _ (fun q _ =>by split_ifs with h; exact (hdQ_lt q h).2; exact Nat.two_pow_pos _)]
      have hc:word (2^104) (2^16) (fun q =>q*(if q < 60160 then dQ q else 0)) =
          word (2^104) (2^16) (fun q =>if q < 60160 then q*dQ q else 0):=zT fun q _ =>by split_ifs <;> simp
      rw [hc,← Z9 (by decide:60160 ≤ 2^16)]
    rw [hdQuadW,hdOffW,hswQuadW,hmulIdx]
    have hbaseW:Nat.add (Nat.add (Nat.mul (word (2^104) 60160 dQ) (Nat.sub Jb 3)) (word (2^104) 60160 dOff))
        (Nat.mul 4 (word (2^104) 60160 (fun q =>q*dQ q))) =
        word (2^104) 60160 (fun q =>dQ q*(Jb - 3)+dOff q+4*(q*dQ q)):=by
      simp only [Zg,Zh,ZN,ZQ,Z2]
      rw [Nat.mul_comm 4,ZQ,Z2]; exact zT fun q _ =>by ring
    rw [hbaseW]
    have hqdwW:(if !zr then Nat.sub (word (2^104) 60160 (fun q =>dQ q*(Jb - 3)+dOff q+4*(q*dQ q))) (word (2^104) 60160 swQ)
        else Nat.add (word (2^104) 60160 (fun q =>dQ q*(Jb - 3)+dOff q+4*(q*dQ q))) (word (2^104) 60160 swQ)) =
        word (2^104) 60160 quadDW:=by
      cases zr
      · simp only [Bool.not_false,↓reduceIte,ZN]; rw [J4 _ _ _ _ hquad_le]
        exact zT fun q hq =>by simpa only [Bool.not_false,↓reduceIte] using hquad_eq q hq
      · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Zg,Z2]
        exact zT fun q hq =>by simpa only [Bool.not_true,Bool.false_eq_true,↓reduceIte] using hquad_eq q hq
    rw [hqdwW,zcJ (by decide:1 ≤ 60160)]
    have hsum_b:∀ q < 60160,∑ t ∈ range (q+1),(if t = 0 then quadDW 0+Y0 else quadDW t) = pf (4*q):=by
      intro q hq
      rw [show q+1 = 1+q by omega,Finset.sum_range_add,Finset.sum_range_one,if_pos rfl]
      have hrest:∑ x ∈ range q,(if 1+x = 0 then quadDW 0+Y0 else quadDW (1+x)) = ∑ x ∈ range q,quadDW (1+x) :=
        Finset.sum_congr rfl fun x _ =>by rw [if_neg (by omega)]
      rw [hrest]; have hfull:=hsum_quad q
      rw [show q+1 = 1+q by omega,Finset.sum_range_add,Finset.sum_range_one] at hfull
      dsimp only [pf]; rw [← hfull]; ring
    have Fd:∑ t ∈ range 60160,(if t = 0 then quadDW 0+Y0 else quadDW t) < 2^104 - 1:=by
      rw [show (60160:ℕ) = 60159+1 by decide,hsum_b 60159 (by decide)]
      exact lt_trans (hpf_lt80 (4*60159) (by decide)) (by decide +kernel)
    rw [zaZ (by decide) _ Fd]
    exact zT fun q hq =>hsum_b q hq
  · intro u hu
    dsimp only [pf,ZR]; push_cast
    have hterm:∀ p ∈ range (u+1),(dw p:ℤ) =
        (B0:ℤ)*((Jb:ℤ)+(p:ℤ)) +
        (140*(((Jb:ℤ)+(if zr then (3:ℤ) else -(3:ℤ))+(p:ℤ))*(f3 p:ℤ)) +
         84*(((Jb:ℤ)+(if zr then (w5:ℤ) else -(w5:ℤ))+(p:ℤ))*(f5 p:ℤ)) +
         60*(((Jb:ℤ)+(if zr then (w7:ℤ) else -(w7:ℤ))+(p:ℤ))*(f7 p:ℤ))) -
        (210*(((Jb:ℤ)+(if zr then -(2:ℤ) else (2:ℤ))+(p:ℤ))*(f2 p:ℤ)) +
         105*(((Jb:ℤ)+(if zr then -(w4:ℤ) else (w4:ℤ))+(p:ℤ))*(f4 p:ℤ)) +
         70*(((Jb:ℤ)+(if zr then -(w6:ℤ) else (w6:ℤ))+(p:ℤ))*(f6 p:ℤ))):=fun p hp =>by
      have hp':p < 4*60160:=by have:=Finset.mem_range.mp hp; omega
      have h:=zex (s:=1) (B0:=B0) (by decide) (by decide) hw4 hw5 hw6 hw7 zr p (f2 p) (f3 p) (f4 p) (f5 p) (f6 p) (f7 p)
        (by have:=hf_neg p (by omega); omega) (by simpa [Nat.one_mul] using hdw_lo p hp')
      dsimp only [dw,d0,sw,rOf] at h ⊢; simp only [Nat.one_mul,Nat.cast_zero,sub_zero,Nat.cast_one,mul_one,one_mul] at h
      push_cast at h ⊢; linarith only [h]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Nat.one_mul,Nat.cast_one,one_mul]; ring
noncomputable def znz {Jb B0 ZU Kq JF:ℕ} {idxM:List ℕ}
    (zdx:3 ≤ Jb) (zbI:0 < B0) (zbJ:60160*(4*B0) < 2^52)
    (zbH:B0*(Jb+4*60160) < 2^60)
    (honesB0:ZU = Nat.mul (zm 52 (2*60160+8)) B0)
    (hmaskN:Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul 52 (2*60160))) 1)
    (hmaskEv:JF = Nat.mul (zm 104 60160) (Nat.sub (Nat.shiftLeft 1 52) 1))
    (hidxM:idxM = JG 16 104) :
    FG Jb (Qf 1 false) (Qg 1 false) (Qh 1 4 false) (Qi 1 5 false) (Qj 1 6 false) (Qk 1 7 false)
      ZU Kq JF idxM false 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      word (2^104) 60160 (fun q =>ZR B0 1 Jb (4*q)):=by
  have JD:(0:ℕ) = word (2^52) (2*60160+8) (fun _ =>0):=by simp [word]
  obtain ⟨pf,hpfW,_,hpfZ⟩:=zeD (Jb:=Jb) (w4:=4) (w5:=5) (w6:=6) (w7:=7) (B0:=B0) (Y0:=0)
    zdx le_rfl le_rfl le_rfl le_rfl (by decide +kernel) false honesB0 hmaskN hmaskEv hidxM
    (f2:=fun _ =>0) (f3:=fun _ =>0) (f4:=fun _ =>0) (f5:=fun _ =>0) (f6:=fun _ =>0) (f7:=fun _ =>0)
    (fun _ _ =>by simpa using zbI) (fun _ _ =>by simpa using zbJ) (fun _ _ =>by simp)
    (fun _ _ =>by simp) (fun p hp =>by simp; exact lt_of_le_of_lt (Nat.mul_le_mul_left B0 (Nat.add_le_add_left hp.le Jb)) zbH)
  rw [← JD] at hpfW
  have hpf_eq:∀ u < 4*60160,pf u = ZR B0 1 Jb u:=fun u hu =>by have hz:=hpfZ u hu; simp at hz; exact_mod_cast hz
  rw [hpfW]; exact zT (b:=2^104) (n:=60160) fun q hq =>hpf_eq (4*q) (by omega)
set_option maxHeartbeats 1600000 in
noncomputable def zgR {s M4 B0 w4 w5 w6 w7:ℕ} (zr:Bool)
    {f2 f3 f4 f5 f6 f7:ℕ → ℕ}
    (hs2:2 ≤ s) (hs4:s ≤ 4)
    (hB0:B0 = if s = 2 then VG else if s = 3 then Vb else Ke)
    (hM4:M4 = if s = 2 then 30080 else if s = 3 then 20054 else 15040)
    (hw4:4 ≤ w4 ∧ w4 ≤ 6) (hw5:5 ≤ w5 ∧ w5 ≤ 12) (hw6:w6 = 12) (hw7:w7 = 16)
    (h2:∀ p < 4*M4+16,f2 p ≤ Y2 s 2)
    (h3:∀ p < 4*M4+16,f3 p ≤ Y2 s 3)
    (h4:∀ p < 4*M4+16,f4 p ≤ 3*Y2 s 4)
    (h5:∀ p < 4*M4+16,f5 p ≤ 8*Y2 s 5)
    (h6:∀ p < 4*M4+16,f6 p ≤ 7*Y2 s 6)
    (h7:∀ p < 4*M4+16,f7 p ≤ 10*Y2 s 7) :
    (∀ p < 4*M4+16,210*f2 p+105*f4 p+70*f6 p < B0) ∧
    (∀ p < 4*M4+16,(2*M4)*(B0+(140*f3 p+84*f5 p+60*f7 p)) < 2^(2*zV s)) ∧
    (∀ p < 4*M4+16,
      Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
      Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p < 2^(2*zV s)) ∧
    (∀ p < 4*M4,
      Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
      Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p ≤
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(YY s+s*p)) ∧
    (∀ p < 4*M4,
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(YY s+s*p) +
      (Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
       Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p) < 2^60):=by
  subst hw6; subst hw7
  let swp:ℕ → ℕ:=fun p =>Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
    Qi s w5 zr*f5 p+Qj s 12 zr*f6 p+Qk s 16 zr*f7 p
  let d0p:ℕ → ℕ:=fun p =>B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p)
  have hc4:Qh s w4 zr ≤ 105*(6*4+3):=by
    interval_cases s <;> cases zr <;> simp only [Qh,rOf,↓reduceIte,Bool.false_eq_true] <;> omega
  have hc5:Qi s w5 zr ≤ 84*(12*4+3):=by
    interval_cases s <;> cases zr <;> simp only [Qi,rOf,↓reduceIte,Bool.false_eq_true] <;> omega
  have zpm:∀ p < 4*M4,1120766 ≤ YY s+s*p:=fun p _ =>by
    interval_cases s <;> (simp [YY,J0]; omega)
  have zpn:∀ p < 4*M4,YY s+s*p ≤ 1400000:=fun p hp =>by
    interval_cases s <;> (simp only [↓reduceIte,show ¬ (3:ℕ) = 2 by decide,show ¬ (4:ℕ) = 2 by decide,show ¬ (4:ℕ) = 3 by decide] at hM4; subst hM4; simp [YY,J0]; omega)
  have hsw_le:∀ p < 4*M4+16,swp p ≤ 10^12:=fun p hp =>by
    have:=h2 p hp; have:=h3 p hp; have:=h4 p hp; have:=h5 p hp; have:=h6 p hp; have:=h7 p hp
    have h4m:=Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m:=Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    dsimp only [swp]
    interval_cases s <;> cases zr <;> (simp [Qf,Qg,Qj,Qk,rOf,Y2] at * <;> omega)
  have hd0_bd:∀ p < 4*M4+16,10^9 ≤ d0p p ∧ d0p p ≤ 70000000000:=fun p hp =>by
    have:=h2 p hp; have:=h3 p hp; have:=h4 p hp; have:=h5 p hp; have:=h6 p hp; have:=h7 p hp
    dsimp only [d0p]
    interval_cases s <;> (simp only [↓reduceIte,show ¬ (3:ℕ) = 2 by decide,show ¬ (4:ℕ) = 2 by decide,show ¬ (4:ℕ) = 3 by decide] at hB0; subst hB0; simp [Y2,VG,Vb,Ke] at *; omega)
  refine ⟨fun p hp =>?_,fun p hp =>?_,fun p hp =>?_,fun p hp =>?_,fun p hp =>?_⟩
  · have:=h2 p hp; have:=h4 p hp; have:=h6 p hp
    interval_cases s <;> (simp only [↓reduceIte,show ¬ (3:ℕ) = 2 by decide,show ¬ (4:ℕ) = 2 by decide,show ¬ (4:ℕ) = 3 by decide] at hB0; subst hB0; simp [Y2,VG,Vb,Ke] at *; omega)
  · have:=h3 p hp; have:=h5 p hp; have:=h7 p hp
    interval_cases s <;> (simp only [↓reduceIte,show ¬ (3:ℕ) = 2 by decide,show ¬ (4:ℕ) = 2 by decide,show ¬ (4:ℕ) = 3 by decide] at hB0 hM4; subst hB0; subst hM4; simp [Y2,VG,Vb,Ke,zV] at *; omega)
  · have hsw:=hsw_le p hp
    have h2W:10^12 < 2^(2*zV s):=by interval_cases s <;> decide +kernel
    exact lt_of_le_of_lt hsw h2W
  · exact le_trans (hsw_le p (by omega)) (le_trans (by decide) (Nat.mul_le_mul (hd0_bd p (by omega)).1 (zpm p hp)))
  · exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (hd0_bd p (by omega)).2 (zpn p hp)) (hsw_le p (by omega))) (by decide +kernel)
noncomputable def zdh {w4 w5 w6 w7:ℕ} (zr:Bool)
    {f2 f3 f4 f5 f6 f7:ℕ → ℕ}
    (hw4:4 ≤ w4 ∧ w4 ≤ 6) (hw5:5 ≤ w5 ∧ w5 ≤ 12) (hw6:w6 = 12) (hw7:w7 = 16)
    (h2:∀ p < 4*60160+16,f2 p ≤ Y2 1 2)
    (h3:∀ p < 4*60160+16,f3 p ≤ Y2 1 3)
    (h4:∀ p < 4*60160+16,f4 p ≤ 3*Y2 1 4)
    (h5:∀ p < 4*60160+16,f5 p ≤ 8*Y2 1 5)
    (h6:∀ p < 4*60160+16,f6 p ≤ 7*Y2 1 6)
    (h7:∀ p < 4*60160+16,f7 p ≤ 10*Y2 1 7) :
    (∀ p < 4*60160+16,210*f2 p+105*f4 p+70*f6 p < Ql) ∧
    (∀ p < 4*60160+16,(2*60160)*(2*(Ql+(140*f3 p+84*f5 p+60*f7 p))) < 2^52) ∧
    (∀ p < 4*60160+16,60160*(4*(Ql+(140*f3 p+84*f5 p+60*f7 p))) < 2^52) ∧
    (∀ p < 4*60160+16,
      4*(Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
           Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p) < 2^52) ∧
    (∀ p < 4*60160,
      Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
      Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p ≤
      (Ql+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(J0+p)) ∧
    (∀ p < 4*60160,
      (Ql+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(J0+p) +
      (Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
       Qi 1 w5 zr*f5 p+Qj 1 w6 zr*f6 p+Qk 1 w7 zr*f7 p) < 2^60):=by
  subst hw6; subst hw7
  have hc4:Qh 1 w4 zr ≤ 630:=by cases zr <;> simp only [Qh,rOf,↓reduceIte,Bool.false_eq_true] <;> omega
  have hc5:Qi 1 w5 zr ≤ 1008:=by cases zr <;> simp only [Qi,rOf,↓reduceIte,Bool.false_eq_true] <;> omega
  refine ⟨fun p hp =>?_,fun p hp =>?_,fun p hp =>?_,fun p hp =>?_,fun p hp =>?_,fun p hp =>?_⟩
  · have:=h2 p hp; have:=h4 p hp; have:=h6 p hp; simp only [Y2,Ql] at *; omega
  · have:=h3 p hp; have:=h5 p hp; have:=h7 p hp; simp only [Y2,Ql] at *; omega
  · have:=h3 p hp; have:=h5 p hp; have:=h7 p hp; simp only [Y2,Ql] at *; omega
  · have:=h2 p hp; have:=h3 p hp; have:=h4 p hp; have:=h5 p hp; have:=h6 p hp; have:=h7 p hp
    have h4m:=Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m:=Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    cases zr <;> (simp only [Qf,Qg,Qj,Qk,rOf,Y2,↓reduceIte,Bool.false_eq_true] at * <;> omega)
  · have:=h2 p (by omega); have:=h3 p (by omega); have:=h4 p (by omega)
    have:=h5 p (by omega); have:=h6 p (by omega); have:=h7 p (by omega)
    have h4m:=Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m:=Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    have hsw_le:Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
        Qi 1 w5 zr*f5 p+Qj 1 12 zr*f6 p+Qk 1 16 zr*f7 p ≤ 10^11:=by
      cases zr <;> (simp only [Qf,Qg,Qj,Qk,rOf,Y2,↓reduceIte,Bool.false_eq_true] at * <;> omega)
    have hd0_ge:10^9 ≤ Ql+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p):=by simp only [Y2,Ql] at *; omega
    have zpk:1120766 ≤ J0+p:=by dsimp only [J0]; omega
    exact le_trans hsw_le (le_trans (by decide) (Nat.mul_le_mul hd0_ge zpk))
  · have:=h2 p (by omega); have:=h3 p (by omega); have:=h4 p (by omega)
    have:=h5 p (by omega); have:=h6 p (by omega); have:=h7 p (by omega)
    have h4m:=Nat.mul_le_mul hc4 ‹f4 p ≤ _›; have h5m:=Nat.mul_le_mul hc5 ‹f5 p ≤ _›
    have hsw_le:Qf 1 zr*f2 p+Qg 1 zr*f3 p+Qh 1 w4 zr*f4 p +
        Qi 1 w5 zr*f5 p+Qj 1 12 zr*f6 p+Qk 1 16 zr*f7 p ≤ 10^11:=by
      cases zr <;> (simp only [Qf,Qg,Qj,Qk,rOf,Y2,↓reduceIte,Bool.false_eq_true] at * <;> omega)
    have hd0_le:Ql+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p) ≤ 20000000000:=by simp only [Y2,Ql] at *; omega
    have zpl:J0+p ≤ 1400000:=by dsimp only [J0]; omega
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hd0_le zpl) hsw_le) (by decide +kernel)
noncomputable def UT {q s c sl k Lc a i:ℕ} {idx:zf B k → ℕ}
    (hs1:1 ≤ s) (hs4:s ≤ 4) (hk1:1 ≤ k) (hk7:k ≤ 7) (hc1:1 ≤ c)
    (hb:zH s c sl idx) (hi:i < c*Lc) (hL:c*Lc+sl ≤ zo s k) :
    zi q B (zq c idx) a i ≤ (sl+1)*Y2 s k:=by
  rw [KA hc1]; split_ifs with Ye
  · have ht:i/c < Lc:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm])
    have hct:c*(i/c) = i:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero Ye)
    calc zi q B idx a (i/c)
        ≤ ∑ r ∈ range (sl+1),count 1 B (zc s) k 0 (c*(i/c)+r):=zgE hb a (i/c)
      _ ≤ ∑ _r ∈ range (sl+1),Y2 s k:=Finset.sum_le_sum fun r hr =>
            FY hs1 hs4 hk1 hk7 (by have:=Finset.mem_range.mp hr; omega)
      _ = (sl+1)*Y2 s k:=by simp
  · exact Nat.zero_le _
noncomputable def zbe {s k w:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (hk2:2 ≤ k) (hk7:k ≤ 7) (hw:w ≤ 16) (want:Bool) :
    (k % 2 = 1 → (K4 s k w want:ℤ) = (YY s:ℤ) - (rOf s k:ℤ)+(if want then (w*s:ℤ) else -(w*s:ℤ))) ∧
    (k % 2 = 0 → (K4 s k w want:ℤ) = (YY s:ℤ) - (rOf s k:ℤ)+(if want then -(w*s:ℤ) else (w*s:ℤ))):=by
  have hdiv_shift:∀ (A:ℕ),w*s ≤ A → (A - w*s)/s = A/s - w:=fun A hle =>by
    have h1:A = (A - w*s)+w*s:=by omega
    conv_rhs =>rw [h1,Nat.add_mul_div_right _ _ (by omega:0 < s),Nat.add_sub_cancel]
  have hsh7_shift:∀ (A:ℕ),(A+w*s+s - 1)/s = (A+s - 1)/s+w:=fun A =>by
    rw [show A+w*s+s - 1 = (A+s - 1)+w*s by omega,Nat.add_mul_div_right _ _ (by omega:0 < s)]
  interval_cases s <;> interval_cases k <;> cases want <;>
    (constructor <;> intro hpar <;> try (exfalso; omega))
  all_goals
    unfold K4 Y9 zx Zn Zl YY rOf
    simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,↓reduceIte,
      show ¬ (2:ℕ) = 7 by decide,show ¬ (3:ℕ) = 7 by decide,show ¬ (4:ℕ) = 7 by decide,
      show ¬ (5:ℕ) = 7 by decide,show ¬ (6:ℕ) = 7 by decide,
      show ¬ (1:ℕ) = 3 by decide,show ¬ (2:ℕ) = 3 by decide,show ¬ (4:ℕ) = 3 by decide,
      show (2:ℕ) % 2 = 0 by decide,show (3:ℕ) % 2 = 1 by decide,show (4:ℕ) % 2 = 0 by decide,
      show (5:ℕ) % 2 = 1 by decide,show (6:ℕ) % 2 = 0 by decide,show (7:ℕ) % 2 = 1 by decide,
      Nat.zero_ne_one,origin,J0]
    first
    | (rw [Nat.sub_add_eq,hdiv_shift _ (by omega)]; omega)
    | (rw [show 7*177483+w*1 - 1120768+1 - 1 = (7*177483 - 1120768)+w*1 by omega,Nat.add_mul_div_right _ _ (by decide)]; omega)
    | (rw [show 7*177483+w*2 - 1120768+2 - 1 = (7*177483 - 1120768+2 - 1)+w*2 by omega,Nat.add_mul_div_right _ _ (by decide)]; omega)
    | (rw [show 7*177483+w*3 - 1120768+3 - 1 = (7*177483 - 1120768+3 - 1)+w*3 by omega,Nat.add_mul_div_right _ _ (by decide)]; omega)
    | (rw [show 7*177483+w*4 - 1120768+4 - 1 = (7*177483 - 1120768+4 - 1)+w*4 by omega,Nat.add_mul_div_right _ _ (by decide)]; omega)
    | omega
noncomputable def zaY {q s a M4 B0 w4 w5 w6 w7 L4f L5f L6f L7f:ℕ}
    {f4:zf B 4 → ℕ} {f5:zf B 5 → ℕ} {f6:zf B 6 → ℕ} {f7:zf B 7 → ℕ}
    {want:Bool} {Y0:ℕ} {pf:ℕ → ℕ}
    (hs1:1 ≤ s) (hs4:s ≤ 4) (YW:s ∣ zw)
    (hw4:w4 ≤ 16) (hw5:w5 ≤ 16) (hw6:w6 ≤ 16) (hw7:w7 ≤ 16)
    (hsh7_le:s*Zn s w7 want ≤ Y9 s 7 w7 want)
    (hbaseZ:(Y0:ℤ) = (Yc:ℤ) +
      (420*(if want then (origin*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) +
                            s*(∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i)) +
                            s*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i)
              else origin*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) +
                   s*(∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i):ℕ) +
       140*(∑ i ∈ range (zx s 3 3 want),(Y9 s 3 3 want+s*i)*zi q B (Yb s 3) a i:ℕ) +
       84*(∑ i ∈ range (zx s 5 w5 want),(Y9 s 5 w5 want+s*i)*zi q B f5 a i:ℕ)) -
      (210*(∑ i ∈ range (zx s 2 2 want),(Y9 s 2 2 (!want)+s*i)*zi q B (Yb s 2) a i:ℕ) +
       105*(∑ i ∈ range (zx s 4 w4 want),(Y9 s 4 w4 (!want)+s*i)*zi q B f4 a i:ℕ) +
       70*(∑ i ∈ range (zx s 6 w6 want),(Y9 s 6 w6 (!want)+s*i)*zi q B f6 a i:ℕ)))
    (hpfZ:∀ u < 4*M4,
      (pf u:ℤ) = (ZR B0 s (YY s) u:ℤ)+(Y0:ℤ) +
        (140*(∑ p ∈ range (u+1),((YY s:ℤ) - (rOf s 3:ℤ)+(if want then (3*s:ℤ) else -(3*s:ℤ))+(s*p:ℤ)) *
          (if zx s 3 3 want+p < zp s 3 then zi q B (Yb s 3) a (zx s 3 3 want+p) else 0:ℕ)) +
         84*(∑ p ∈ range (u+1),((YY s:ℤ) - (rOf s 5:ℤ)+(if want then (w5*s:ℤ) else -(w5*s:ℤ))+(s*p:ℤ)) *
          (if zx s 5 w5 want+p < L5f then zi q B f5 a (zx s 5 w5 want+p) else 0:ℕ)) +
         60*(∑ p ∈ range (u+1),((YY s:ℤ) - (rOf s 7:ℤ)+(if want then (w7*s:ℤ) else -(w7*s:ℤ))+(s*p:ℤ)) *
          (if Zn s w7 want ≤ p ∧ p - Zn s w7 want < L7f then zi q B f7 a (p - Zn s w7 want) else 0:ℕ))) -
        (210*(∑ p ∈ range (u+1),((YY s:ℤ) - (rOf s 2:ℤ)+(if want then -(2*s:ℤ) else (2*s:ℤ))+(s*p:ℤ)) *
          (if zx s 2 2 want+p < zp s 2 then zi q B (Yb s 2) a (zx s 2 2 want+p) else 0:ℕ)) +
         105*(∑ p ∈ range (u+1),((YY s:ℤ) - (rOf s 4:ℤ)+(if want then -(w4*s:ℤ) else (w4*s:ℤ))+(s*p:ℤ)) *
          (if zx s 4 w4 want+p < L4f then zi q B f4 a (zx s 4 w4 want+p) else 0:ℕ)) +
         70*(∑ p ∈ range (u+1),((YY s:ℤ) - (rOf s 6:ℤ)+(if want then -(w6*s:ℤ) else (w6*s:ℤ))+(s*p:ℤ)) *
          (if zx s 6 w6 want+p < L6f then zi q B f6 a (zx s 6 w6 want+p) else 0:ℕ))))
    {u j:ℕ} (hu:u < 4*M4) (hj:J0 ≤ j)
    (hk2:Zl s 2 2 (!want) ≤ j ∧ (j - Zl s 2 2 (!want))/s = zx s 2 2 want+u ∧ zx s 2 2 want+u < zp s 2)
    (hk3:Zl s 3 3 want ≤ j ∧ (j - Zl s 3 3 want)/s = zx s 3 3 want+u ∧ zx s 3 3 want+u < zp s 3)
    (hk4:Zl s 4 w4 (!want) ≤ j ∧ (j - Zl s 4 w4 (!want))/s = zx s 4 w4 want+u ∧ zx s 4 w4 want+u < L4f)
    (hk5:Zl s 5 w5 want ≤ j ∧ (j - Zl s 5 w5 want)/s = zx s 5 w5 want+u ∧ zx s 5 w5 want+u < L5f)
    (hk6:Zl s 6 w6 (!want) ≤ j ∧ (j - Zl s 6 w6 (!want))/s = zx s 6 w6 want+u ∧ zx s 6 w6 want+u < L6f)
    (h7lt:j < Zl s 7 w7 want → u < Zn s w7 want)
    (h7ge:Zl s 7 w7 want ≤ j → Zn s w7 want ≤ u ∧ (j - Zl s 7 w7 want)/s = u - Zn s w7 want ∧ u - Zn s w7 want < L7f) :
    (pf u:ℤ) = (ZR B0 s (YY s) u:ℤ)+(Yc:ℤ) +
      (if want then (VX s q w4 w5 w6 w7 f4 f5 f6 f7 a j).hi
       else (VX s q w4 w5 w6 w7 f4 f5 f6 f7 a j).lo):=by
  have hk1:=znA (q:=q) (a:=a) hs1 hs4 YW hj
  have h1Z:((if want then (origin*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) +
                            s*(∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i)) +
                            s*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i)
              else origin*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) +
                   s*(∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i):ℕ):ℤ) =
      if want then (Uf s q B 1 a j:ℤ) else (Un s q B 1 a j:ℤ):=by
    cases want; simp only [Bool.false_eq_true,↓reduceIte]; exact_mod_cast hk1.1; simp only [↓reduceIte]; exact_mod_cast hk1.2
  have hr2:=zcu (s:=s) (q:=q) (k:=2) (w:=2) (f:=index (zc s)) (c:=a) (wEff:=K4 s 2 2 want) (useHi:=!want) hk2.1 hk2.2.1 hk2.2.2 rfl (by simp [K4])
  have hr3:=zcu (s:=s) (q:=q) (k:=3) (w:=3) (f:=index (zc s)) (c:=a) (wEff:=K4 s 3 3 want) (useHi:=want) hk3.1 hk3.2.1 hk3.2.2 rfl (by simp [K4])
  have hr4:=zcu (s:=s) (q:=q) (k:=4) (w:=w4) (f:=f4) (c:=a) (wEff:=K4 s 4 w4 want) (useHi:=!want) hk4.1 hk4.2.1 hk4.2.2 rfl (by simp [K4])
  have hr5:=zcu (s:=s) (q:=q) (k:=5) (w:=w5) (f:=f5) (c:=a) (wEff:=K4 s 5 w5 want) (useHi:=want) hk5.1 hk5.2.1 hk5.2.2 rfl (by simp [K4])
  have hr6:=zcu (s:=s) (q:=q) (k:=6) (w:=w6) (f:=f6) (c:=a) (wEff:=K4 s 6 w6 want) (useHi:=!want) hk6.1 hk6.2.1 hk6.2.2 rfl (by simp [K4])
  have hr7:=zs2 (s:=s) (q:=q) (w7:=w7) (f:=f7) (c:=a) (wEff:=K4 s 7 w7 want) (useHi:=want) h7lt h7ge rfl hsh7_le (by simp [K4])
  have hw2':=(zbe (k:=2) (w:=2) hs1 hs4 (by decide) (by decide) (by decide:2 ≤ 16) want).2 (by decide)
  have hw3':=(zbe (k:=3) (w:=3) hs1 hs4 (by decide) (by decide) (by decide:3 ≤ 16) want).1 (by decide)
  have hw4':=(zbe (k:=4) (w:=w4) hs1 hs4 (by decide) (by decide) hw4 want).2 (by decide)
  have hw5':=(zbe (k:=5) (w:=w5) hs1 hs4 (by decide) (by decide) hw5 want).1 (by decide)
  have hw6':=(zbe (k:=6) (w:=w6) hs1 hs4 (by decide) (by decide) hw6 want).2 (by decide)
  have hw7':=(zbe (k:=7) (w:=w7) hs1 hs4 (by decide) (by decide) hw7 want).1 (by decide)
  simp only [Nat.cast_ofNat] at hw2' hw3'
  have hsum_cast (w:ℕ) (g:ℕ → ℕ) :
      ∑ p ∈ range (u+1),((w:ℤ)+(s*p:ℤ))*(g p:ℤ) = ((∑ p ∈ range (u+1),(w+s*p)*g p:ℕ):ℤ):=by
    push_cast; exact Finset.sum_congr rfl fun p _ =>by ring
  have hpf:=hpfZ u hu
  rw [← hw3',← hw5',← hw7',← hw2',← hw4',← hw6',hsum_cast,hsum_cast,hsum_cast,hsum_cast,hsum_cast,hsum_cast,hbaseZ,h1Z] at hpf
  cases want
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false] at hr2 hr3 hr4 hr5 hr6 hr7 hpf ⊢
    rw [zk3,ziV (k:=2),zi6 (k:=3)]
    dsimp only [Yb] at hpf
    have z2:=congrArg (Nat.cast (R:=ℤ)) hr2; rw [Nat.cast_add] at z2
    have z3:=congrArg (Nat.cast (R:=ℤ)) hr3; rw [Nat.cast_add] at z3
    have z4:=congrArg (Nat.cast (R:=ℤ)) hr4; rw [Nat.cast_add] at z4
    have z5:=congrArg (Nat.cast (R:=ℤ)) hr5; rw [Nat.cast_add] at z5
    have z6:=congrArg (Nat.cast (R:=ℤ)) hr6; rw [Nat.cast_add] at z6
    have z7:=congrArg (Nat.cast (R:=ℤ)) hr7
    linarith only [hpf,z2,z3,z4,z5,z6,z7]
  · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true] at hr2 hr3 hr4 hr5 hr6 hr7 hpf ⊢
    rw [zk2,zi6 (k:=2),ziV (k:=3)]
    dsimp only [Yb] at hpf
    have z2:=congrArg (Nat.cast (R:=ℤ)) hr2; rw [Nat.cast_add] at z2
    have z3:=congrArg (Nat.cast (R:=ℤ)) hr3; rw [Nat.cast_add] at z3
    have z4:=congrArg (Nat.cast (R:=ℤ)) hr4; rw [Nat.cast_add] at z4
    have z5:=congrArg (Nat.cast (R:=ℤ)) hr5; rw [Nat.cast_add] at z5
    have z6:=congrArg (Nat.cast (R:=ℤ)) hr6; rw [Nat.cast_add] at z6
    have z7:=congrArg (Nat.cast (R:=ℤ)) hr7
    linarith only [hpf,z2,z3,z4,z5,z6,z7]
noncomputable def zbl {a b:Bool} (h:(a || b) ≠ true):a ≠ true ∧ b ≠ true:=by cases a <;> cases b <;> simp at h ⊢
noncomputable def F2 {a:Bool} (h:(!a) ≠ true):a = true:=by cases a <;> simp at h ⊢
noncomputable def Fj {a b:Bool} (h:(!a || !b) ≠ true):a = true ∧ b = true:=by
  have ⟨h1,h2⟩:=zbl h; exact ⟨F2 h1,F2 h2⟩
noncomputable def zkc {a b c:Bool} (h:(!a || !b || !c) ≠ true):a = true ∧ b = true ∧ c = true:=by
  have ⟨h1,hc⟩:=zbl h; have ⟨ha,hb⟩:=Fj h1; exact ⟨ha,hb,F2 hc⟩
noncomputable def zfG {a b c d:Bool} (h:(!a || !b || !c || !d) ≠ true):a = true ∧ b = true ∧ c = true ∧ d = true:=by
  have ⟨h1,hd⟩:=zbl h; have ⟨ha,hb,hc⟩:=zkc h1; exact ⟨ha,hb,hc,F2 hd⟩
noncomputable def zrm {a b c d e f:Bool} (h:(!a || !b || !c || !d || !e || !f) ≠ true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true:=by
  have ⟨h1,hf⟩:=zbl h; have ⟨h2,he⟩:=zbl h1
  have ⟨ha,hb,hc,hd⟩:=zfG h2; exact ⟨ha,hb,hc,hd,F2 he,F2 hf⟩
noncomputable def Iq (lo:ℕ):ℕ → (ℕ → Bool) → Bool
  | 0,_ =>true
  | k+1,f =>f (Nat.add lo k) && Iq lo k f
noncomputable def F4 (lo n:ℕ) (f:ℕ → Bool)
    (h:Iq lo n f = true):∀ idx,lo ≤ idx → idx < lo+n → f idx = true:=by
  induction n with
  | zero =>intro idx h1 h2; omega
  | succ k ih =>
    unfold Iq at h; obtain ⟨hf,hr⟩:=Bool.and_eq_true_iff.mp h
    intro idx h1 h2; by_cases he:idx = lo+k; subst he; exact hf; exact ih hr idx h1 (by omega)

end GridCheck

end B6f45

end
