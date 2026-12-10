import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried03

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace Grid
noncomputable def psi (q a n:ℕ):ℝ :=
  ∑ k ∈ Finset.range (n+1) with k % q = a % q,ArithmeticFunction.vonMangoldt k
noncomputable def zd4 (q a:ℕ):Monotone (psi q a):=by
  intro l n hln
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln))
  · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
noncomputable def interpolate (q a l n u:ℕ) (hl:2 ≤ l) (hln:l ≤ n) (hnu:n ≤ u)
    (lower:(u:ℝ)/q.totient - (l:ℝ)/(840*Real.log (u:ℝ)) ≤ psi q a l)
    (upper:psi q a u ≤ (l:ℝ)/q.totient+(l:ℝ)/(840*Real.log (u:ℝ))) :
    |psi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log (n:ℝ)):=by
  have hn:1 < n:=by omega
  have hnR:1 < (n:ℝ):=by exact_mod_cast hn
  have hlnR:(l:ℝ) ≤ n:=by exact_mod_cast hln
  have hnuR:(n:ℝ) ≤ u:=by exact_mod_cast hnu
  have hlog:0 < Real.log (n:ℝ):=Real.log_pos hnR
  have hden:0 < 840*Real.log (n:ℝ):=by positivity
  have hden':840*Real.log (n:ℝ) ≤ 840*Real.log (u:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hnR]) hnuR) (by norm_num)
  have budget:(l:ℝ)/(840*Real.log (u:ℝ)) ≤ (n:ℝ)/(840*Real.log (n:ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain:=div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient:(0:ℝ) ≤ _)
  have highMain:=div_le_div_of_nonneg_right hnuR (Nat.cast_nonneg q.totient:(0:ℝ) ≤ _)
  apply abs_le.mpr
  constructor
  · linarith only [lower,zd4 q a hln,highMain,budget]
  · linarith only [upper,zd4 q a hnu,lowMain,budget]
noncomputable def interpolate_twice (q a l n u:ℕ) (hl:2 ≤ l) (hln:l ≤ n) (hnu:n ≤ u)
    (lower:(u:ℝ)/q.totient - (l:ℝ)/(840*Real.log (u:ℝ))+Real.log (u:ℝ) ≤ psi q a l)
    (upper:psi q a u ≤ (l:ℝ)/q.totient+(l:ℝ)/(840*Real.log (u:ℝ)) - Real.log (u:ℝ)) :
    |psi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log (n:ℝ)) - Real.log (n:ℝ):=by
  have hn:1 < n:=by omega
  have hnR:1 < (n:ℝ):=by exact_mod_cast hn
  have hlnR:(l:ℝ) ≤ n:=by exact_mod_cast hln
  have hnuR:(n:ℝ) ≤ u:=by exact_mod_cast hnu
  have hlog:0 < Real.log (n:ℝ):=Real.log_pos hnR
  have hlogu:Real.log (n:ℝ) ≤ Real.log (u:ℝ):=Real.log_le_log (by linarith only [hnR]) hnuR
  have hden:0 < 840*Real.log (n:ℝ):=by positivity
  have hden':840*Real.log (n:ℝ) ≤ 840*Real.log (u:ℝ) :=
    mul_le_mul_of_nonneg_left hlogu (by norm_num)
  have budget:(l:ℝ)/(840*Real.log (u:ℝ)) ≤ (n:ℝ)/(840*Real.log (n:ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain:=div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient:(0:ℝ) ≤ _)
  have highMain:=div_le_div_of_nonneg_right hnuR (Nat.cast_nonneg q.totient:(0:ℝ) ≤ _)
  apply abs_le.mpr
  constructor
  · linarith only [lower,zd4 q a hln,highMain,budget,hlogu]
  · linarith only [upper,zd4 q a hnu,lowMain,budget,hlogu]
end Grid
end
section
namespace ShiftPack
open Finset Words
noncomputable def Zg (a b:ℕ):Nat.add a b = a+b:=rfl
noncomputable def ZN (a b:ℕ):Nat.sub a b = a - b:=rfl
noncomputable def Zh (a b:ℕ):Nat.mul a b = a*b:=rfl
noncomputable def KH (a b:ℕ):Nat.div a b = a/b:=rfl
noncomputable def Kc (a b:ℕ):Nat.mod a b = a % b:=rfl
noncomputable def ZP (a b:ℕ):Nat.shiftLeft a b = a <<< b:=rfl
noncomputable def Qv (a b:ℕ):Nat.shiftRight a b = a >>> b:=rfl
noncomputable def Qy (a b:ℕ):Nat.land a b = a &&& b:=rfl
noncomputable def zT {b n:ℕ} {f g:ℕ → ℕ} (h:∀ i < n,f i = g i) :
    word b n f = word b n g :=
  Finset.sum_congr rfl fun i hi =>congrArg (· * b^i) (h i (Finset.mem_range.mp hi))
noncomputable def za3:ℕ → ℕ → ℕ → ℕ
  | 0,_,v =>v
  | d+1,w,v =>zb v fun v =>za3 d (Nat.mul 2 w) (Nat.add v (Nat.shiftLeft v w))
noncomputable def zkX (d w v:ℕ) :
    za3 d w v = word (2^w) (2^d) (fun _ =>v):=by
  induction d generalizing w v with
  | zero =>simp [za3,word]
  | succ d ih =>
    rw [za3,bindN_eq,ih]
    change word (2^(2*w)) (2^d) (fun _ =>v+v <<< w) = word (2^w) (2^(d+1)) (fun _ =>v)
    simp only [word,Nat.shiftLeft_eq]
    have hpow2:∀ i:ℕ,(2^(2*w))^i = (2^w)^(2*i):=fun i =>by
      rw [← pow_mul,← pow_mul]; congr 1; ring
    have hsplit:∀ k:ℕ,∑ i ∈ range k,(v+v*2^w)*(2^(2*w))^i =
        ∑ i ∈ range (2*k),v*(2^w)^i:=by
      intro k
      induction k with
      | zero =>simp
      | succ k ihk =>
        rw [sum_range_succ,ihk,show 2*(k+1) = 2*k+1+1 by omega,
          sum_range_succ,sum_range_succ,hpow2 k,pow_succ]
        ring
    rw [pow_succ']
    exact hsplit (2^d)
noncomputable def Yj (d w k:ℕ):ℕ :=
  za3 d w (Nat.sub (Nat.shiftLeft 1 k) 1)
noncomputable def Kz (d w k:ℕ) :
    Yj d w k = word (2^w) (2^d) (fun _ =>2^k - 1):=by
  rw [Yj,zkX]
  change word (2^w) (2^d) (fun _ =>(1 <<< k) - 1) = _
  rw [Nat.one_shiftLeft]
noncomputable def VT {w n s k:ℕ} (hw:0 < w) (hsk:k+s ≤ w) (f:ℕ → ℕ)
    (hf:∀ i < n,f i < 2^w) :
    (word (2^w) n f >>> s) &&& word (2^w) n (fun _ =>2^k - 1) =
      word (2^w) n (fun i =>(f i >>> s) % 2^k):=by
  have hk_lt:2^k - 1 < 2^w:=by
    have h1:=Nat.pow_le_pow_right (by decide:0 < 2) (by omega:k ≤ w)
    have h2:=Nat.two_pow_pos k
    omega
  have YX:∀ i < n,(f i >>> s) % 2^k < 2^w:=fun i _ =>
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hwhole:((word (2^w) n f >>> s) &&& word (2^w) n (fun _ =>2^k - 1)) < (2^w)^n :=
    lt_of_le_of_lt Nat.and_le_right (QD _ _ _ (Nat.two_pow_pos w) (fun _ _ =>hk_lt))
  apply zlW hw hwhole YX
  intro i hi
  rw [zfu hsk (Kp w n _ (fun _ _ =>hk_lt) hi),Kp w n f hf hi]
noncomputable def Va (m w h x:ℕ):ℕ :=
  zb x fun x =>
  zb m fun m =>
  Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x w) m) h)
noncomputable def VS:ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x =>x
  | d+1,w,h,x =>
    zb x fun x =>
    zb (Yj d (Nat.mul 2 w) h) fun m =>
    zb (Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x w) m) h)) fun r =>
    VS d (Nat.mul 2 w) (Nat.mul 2 h) r
noncomputable def word_pair_group (w n:ℕ) (f:ℕ → ℕ) :
    word (2^w) (2*n) f =
      word (2^(2*w)) n (fun i =>f (2*i)+f (2*i+1)*2^w):=by
  induction n with
  | zero =>simp [word]
  | succ n ih =>
    unfold word at ih ⊢
    have hp:(2^(2*w))^n = (2^w)^(2*n):=by
      rw [← pow_mul,← pow_mul]; congr 1; ring
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ]
    dsimp only
    rw [hp,pow_succ]
    ring
noncomputable def ztZ {d w h:ℕ} (hh:0 < h) (hle:h ≤ w) (f:ℕ → ℕ)
    (hf:∀ i < 2^(d+1),f i < 2^h) :
    Va (Yj d (2*w) h) w h (word (2^w) (2^(d+1)) f) =
      word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^h):=by
  have hw:0 < w:=lt_of_lt_of_le hh hle
  have h2w:0 < 2*w:=by omega
  have hfg:∀ i < 2^d,f (2*i)+f (2*i+1)*2^w < 2^(2*w):=fun i hi =>by
    have h0:f (2*i) < 2^w:=(hf (2*i) (by rw [pow_succ']; omega)).trans_le (Nat.pow_le_pow_right (by decide) hle)
    have h1:f (2*i+1) < 2^w:=(hf (2*i+1) (by rw [pow_succ']; omega)).trans_le (Nat.pow_le_pow_right (by decide) hle)
    have hpw:2^(2*w) = 2^w*2^w:=by rw [two_mul,pow_add]
    rw [hpw]; nlinarith
  have hgroup:word (2^w) (2^(d+1)) f =
      word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w):=by
    rw [pow_succ',word_pair_group]
  have hlo:(word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w) >>> 0) &&&
      Yj d (2*w) h = word (2^(2*w)) (2^d) (fun i =>f (2*i)):=by
    rw [Kz,VT h2w (by omega) _ hfg]
    apply sum_congr rfl; intro i hi
    have hlt:=mem_range.mp hi
    have h0:f (2*i) < 2^h:=hf (2*i) (by rw [pow_succ']; omega)
    have hdvd:2^h ∣ 2^w:=Nat.pow_dvd_pow 2 hle
    obtain ⟨c,hc⟩:=hdvd
    simp only [Nat.shiftRight_zero,hc,show f (2*i)+f (2*i+1)*(2^h*c) =
      f (2*i)+2^h*(f (2*i+1)*c) by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  have hhi:(word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w) >>> w) &&&
      Yj d (2*w) h = word (2^(2*w)) (2^d) (fun i =>f (2*i+1)):=by
    rw [Kz,VT h2w (by omega) _ hfg]
    apply sum_congr rfl; intro i hi
    have hlt:=mem_range.mp hi
    have h0:f (2*i) < 2^w:=(hf (2*i) (by rw [pow_succ']; omega)).trans_le (Nat.pow_le_pow_right (by decide) hle)
    have h1:f (2*i+1) < 2^h:=hf (2*i+1) (by rw [pow_succ']; omega)
    dsimp only
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt h0,Nat.zero_add,Nat.mod_eq_of_lt h1]
  unfold Va
  rw [bindN_eq,bindN_eq]
  change (word (2^w) (2^(d+1)) f &&& Yj d (2*w) h) +
    (((word (2^w) (2^(d+1)) f >>> w) &&& Yj d (2*w) h) <<< h) = _
  rw [hgroup]
  have hlo':word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w) &&&
      Yj d (2*w) h = word (2^(2*w)) (2^d) (fun i =>f (2*i)):=by
    simpa only [Nat.shiftRight_zero] using hlo
  rw [hlo',hhi,Nat.shiftLeft_eq,ZQ,Z2]
noncomputable def Pd (d w h:ℕ) (hh:0 < h) (hle:h ≤ w) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^h) :
    VS d w h (word (2^w) (2^d) f) = word (2^h) (2^d) f:=by
  induction d generalizing w h f with
  | zero =>simp [VS,word]
  | succ d ih =>
    rw [VS,bindN_eq,bindN_eq,bindN_eq]
    have U9:Nat.add (Nat.land (word (2^w) (2^(d+1)) f) (Yj d (Nat.mul 2 w) h))
        (Nat.shiftLeft (Nat.land (Nat.shiftRight (word (2^w) (2^(d+1)) f) w) (Yj d (Nat.mul 2 w) h)) h) =
        word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^h):=by
      have hs:=ztZ hh hle f hf
      unfold Va at hs; rw [bindN_eq,bindN_eq] at hs; exact hs
    rw [U9]
    have hfit2:∀ i < 2^d,f (2*i)+f (2*i+1)*2^h < 2^(2*h):=fun i hi =>by
      have h0:=hf (2*i) (by rw [pow_succ']; omega)
      have h1:=hf (2*i+1) (by rw [pow_succ']; omega)
      have hp:2^(2*h) = 2^h*2^h:=by rw [two_mul,pow_add]
      rw [hp]; nlinarith
    change VS d (2*w) (2*h) _ = _
    rw [ih (2*w) (2*h) (by omega) (by omega) _ hfit2]
    rw [pow_succ',word_pair_group]
noncomputable def expand:ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x =>x
  | d+1,w,h,x =>
    zb x fun x =>
    zb (expand d (Nat.mul 2 w) (Nat.mul 2 h) x) fun r =>
    zb (Yj d (Nat.mul 2 h) w) fun m =>
    Nat.add (Nat.land r m) (Nat.shiftLeft (Nat.land (Nat.shiftRight r w) m) h)
noncomputable def znF (d w h:ℕ) (hw:0 < w) (hle:w ≤ h) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    expand d w h (word (2^w) (2^d) f) = word (2^h) (2^d) f:=by
  induction d generalizing w h f with
  | zero =>simp [expand,word]
  | succ d ih =>
    rw [expand,bindN_eq]
    have hgroup:word (2^w) (2^(d+1)) f =
        word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w):=by
      rw [pow_succ',word_pair_group]
    have hfit2:∀ i < 2^d,f (2*i)+f (2*i+1)*2^w < 2^(2*w):=fun i hi =>by
      have h0:=hf (2*i) (by rw [pow_succ']; omega)
      have h1:=hf (2*i+1) (by rw [pow_succ']; omega)
      have hp:2^(2*w) = 2^w*2^w:=by rw [two_mul,pow_add]
      rw [hp]; nlinarith
    rw [hgroup]
    change zb (expand d (2*w) (2*h) _) _ = _
    rw [ih (2*w) (2*h) (by omega) (by omega) _ hfit2,bindN_eq,bindN_eq]
    have h2h:0 < 2*h:=by omega
    have hfg:∀ i < 2^d,f (2*i)+f (2*i+1)*2^w < 2^(2*h):=fun i hi =>
      (hfit2 i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlo:(word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w) >>> 0) &&&
        Yj d (2*h) w = word (2^(2*h)) (2^d) (fun i =>f (2*i)):=by
      rw [Kz,VT h2h (by omega) _ hfg]
      apply sum_congr rfl; intro i hi
      have h0:=hf (2*i) (by rw [pow_succ']; have:=mem_range.mp hi; omega)
      dsimp only
      simp only [Nat.shiftRight_zero,Nat.mul_comm (f (2*i+1)),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    have hhi:(word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w) >>> w) &&&
        Yj d (2*h) w = word (2^(2*h)) (2^d) (fun i =>f (2*i+1)):=by
      rw [Kz,VT h2h (by omega) _ hfg]
      apply sum_congr rfl; intro i hi
      have h0:=hf (2*i) (by rw [pow_succ']; have:=mem_range.mp hi; omega)
      have h1:=hf (2*i+1) (by rw [pow_succ']; have:=mem_range.mp hi; omega)
      dsimp only
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt h0,Nat.zero_add,Nat.mod_eq_of_lt h1]
    change (word (2^(2*h)) (2^d) _ &&& Yj d (2*h) w) +
      (((word (2^(2*h)) (2^d) _ >>> w) &&& Yj d (2*h) w) <<< h) = _
    have hlo':word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w) &&&
        Yj d (2*h) w = word (2^(2*h)) (2^d) (fun i =>f (2*i)):=by
      simpa only [Nat.shiftRight_zero] using hlo
    rw [hlo',hhi,Nat.shiftLeft_eq,ZQ,Z2,pow_succ',word_pair_group]
noncomputable def Z9 {w n m:ℕ} (hnm:n ≤ m) (f:ℕ → ℕ) :
    word (2^w) n f = word (2^w) m (fun i =>if i < n then f i else 0):=by
  have heq:m = n+(m - n):=by omega
  rw [heq,Words.split]
  have h1:word (2^w) n (fun i =>if i < n then f i else 0) = word (2^w) n f :=
    sum_congr rfl fun i hi =>by simp [mem_range.mp hi]
  have h2:word (2^w) (m - n) (fun j =>if n+j < n then f (n+j) else 0) = 0 :=
    sum_eq_zero fun j _ =>by simp
  rw [h1,h2,Nat.mul_zero,Nat.add_zero]
noncomputable def zc6 (w b:ℕ):ℕ :=
  zb (Nat.mul w (Nat.shiftLeft 1 b)) fun halfW =>
  zb (Nat.sub (Nat.shiftLeft 1 halfW) 1) fun chunk =>
  za3 (Nat.sub 16 b) (Nat.mul 2 halfW) (Nat.shiftLeft chunk halfW)
noncomputable def zuY {w b j:ℕ} (hw:0 < w) (hb:b < 17) :
    (zc6 w b).testBit j = (decide (j/w < 2^17) && (j/w).testBit b):=by
  unfold zc6
  simp only [bindN_eq,zkX]
  set halfW:=w*2^b
  have hhalf:0 < halfW:=Nat.mul_pos hw (Nat.two_pow_pos b)
  have h2half:0 < 2*halfW:=by omega
  have hchunk:((1 <<< halfW) - 1) <<< halfW < 2^(2*halfW):=by
    rw [Nat.one_shiftLeft,Nat.shiftLeft_eq,two_mul,pow_add]
    have hp:=Nat.two_pow_pos halfW
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp Nat.zero_lt_one) hp
  have VD:2^(16 - b)*(2*2^b) = 2^17:=by
    rw [show 2*2^b = 2^(b+1) by rw [pow_succ'],← pow_add,show 16 - b+(b+1) = 17 by omega]
  have hbm_rw:word (2^Nat.mul 2 (w.mul (Nat.shiftLeft 1 b))) (2^Nat.sub 16 b)
      (fun _ =>((Nat.shiftLeft 1 (w.mul (Nat.shiftLeft 1 b))).sub 1).shiftLeft (w.mul (Nat.shiftLeft 1 b))) =
      word (2^(2*halfW)) (2^(16 - b)) (fun _ =>((1 <<< halfW) - 1) <<< halfW):=by
    have h1b:Nat.shiftLeft 1 b = 2^b:=Nat.one_shiftLeft b
    simp only [Zh,ZN,ZP]
    rw [show (1:ℕ) <<< b = 2^b from Nat.one_shiftLeft b]
  rw [hbm_rw,QI h2half _ (fun _ _ =>hchunk)]
  have hdiv2:j/(2*halfW) = (j/w)/(2*2^b):=by
    rw [Nat.div_div_eq_div_mul]; congr 1; dsimp [halfW]; ring
  have hlt_iff:j/(2*halfW) < 2^(16 - b) ↔ j/w < 2^17:=by
    rw [hdiv2,Nat.div_lt_iff_lt_mul (by positivity:0 < 2*2^b),VD]
  by_cases hlive:j/w < 2^17
  · rw [decide_eq_true (hlt_iff.mpr hlive),decide_eq_true hlive,Bool.true_and,Bool.true_and]
    rw [Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    have hrem_lt:j % (2*halfW) < 2*halfW:=Nat.mod_lt _ h2half
    have hmod_le:halfW ≤ j % (2*halfW) ↔ (j/w)/2^b % 2 = 1:=by
      have h1:j % (2*halfW)/halfW = (j/halfW) % 2:=by
        have hdm:=Nat.div_add_mod j (2*halfW)
        have hdiv_r:j/halfW = 2*(j/(2*halfW))+j % (2*halfW)/halfW:=by
          have hrew:2*halfW*(j/(2*halfW))+j % (2*halfW) =
              halfW*(2*(j/(2*halfW)))+j % (2*halfW):=by ring
          conv_lhs =>rw [← hdm,hrew,Nat.mul_add_div hhalf]
        rw [hdiv_r,Nat.mul_add_mod]
        have:j % (2*halfW)/halfW < 2:=(Nat.div_lt_iff_lt_mul hhalf).mpr (by omega)
        exact (Nat.mod_eq_of_lt this).symm
      have h2:j/halfW = (j/w)/2^b:=by
        rw [Nat.div_div_eq_div_mul]
      rw [← h2,← h1]
      have hqlt:j % (2*halfW)/halfW < 2:=(Nat.div_lt_iff_lt_mul hhalf).mpr (by omega)
      constructor
      · intro hge
        have:1 ≤ j % (2*halfW)/halfW:=(Nat.le_div_iff_mul_le hhalf).mpr (by omega)
        omega
      · intro heq1
        have h1le:1*halfW ≤ j % (2*halfW):=(Nat.le_div_iff_mul_le hhalf).mp (by omega)
        omega
    have htb:(j/w).testBit b = decide ((j/w)/2^b % 2 = 1):=by
      rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
      cases h:(j/w)/2^b % 2 with
      | zero =>rfl
      | succ k =>
        have:(j/w)/2^b % 2 < 2:=Nat.mod_lt _ (by decide)
        have:k = 0:=by omega
        subst this; rfl
    rw [htb]
    by_cases hge:halfW ≤ j % (2*halfW)
    · have Qm:j % (2*halfW) - halfW < halfW:=by omega
      rw [decide_eq_true hge,decide_eq_true Qm,Bool.true_and,decide_eq_true (hmod_le.mp hge)]
    · rw [decide_eq_false hge,Bool.false_and,decide_eq_false (fun hc =>hge (hmod_le.mpr hc))]
  · rw [decide_eq_false (fun hc =>hlive (hlt_iff.mp hc)),decide_eq_false hlive,Bool.false_and,Bool.false_and]
noncomputable def EG (w:ℕ):ℕ → ℕ → ℕ → ℕ
  | 0,_,acc =>acc
  | k+1,x,acc =>
    zb (Nat.sub 16 k) fun b =>
    zb (Nat.land x (zc6 w b)) fun zq6 =>
    EG w k x (Nat.add acc (Nat.shiftLeft zq6 b))
noncomputable def zl8 {w b:ℕ} (hw:0 < w) (hb:b < 17) (f:ℕ → ℕ)
    (hf:∀ i < 2^17,f i < 2^w) :
    word (2^w) (2^17) f &&& zc6 w b =
      word (2^w) (2^17) (fun i =>if i.testBit b then f i else 0):=by
  have YX:∀ i < 2^17,(if i.testBit b then f i else 0) < 2^w:=fun i hi =>by
    split_ifs; exact hf i hi; exact Nat.two_pow_pos w
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and,QI hw _ hf,zuY hw hb,QI hw _ YX]
  by_cases h:j/w < 2^17
  · cases ht:(j/w).testBit b
    · simp only [decide_eq_true h,Bool.true_and,Bool.and_false,ht,Bool.false_eq_true,↓reduceIte,Nat.zero_testBit]
    · simp only [decide_eq_true h,Bool.true_and,Bool.and_true,ht,↓reduceIte]
  · simp only [decide_eq_false h,Bool.false_and]
noncomputable def zuj (n k:ℕ) (hn:n < 2^k) :
    ∑ b ∈ range k,(if n.testBit b then 2^b else 0) = n:=by
  induction k generalizing n with
  | zero =>simp at hn; subst hn; simp
  | succ k ih =>
    rw [sum_range_succ]
    have Ye:n % 2^k < 2^k:=Nat.mod_lt _ (Nat.two_pow_pos k)
    have hlow:∀ b ∈ range k,n.testBit b = (n % 2^k).testBit b:=fun b hb =>by
      rw [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hb),Bool.true_and]
    rw [sum_congr rfl (fun b hb =>by rw [hlow b hb]),ih (n % 2^k) Ye]
    have hdm:=Nat.div_add_mod n (2^k)
    have hq:n/2^k < 2:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [pow_succ'] at hn; omega)
    have htb:n.testBit k = decide (n/2^k = 1):=by
      rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod,Nat.mod_eq_of_lt hq]
      cases hq':n/2^k with
      | zero =>rfl
      | succ m =>
        have:m = 0:=by omega
        subst this; rfl
    rw [htb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq) with h0 | h1
    · rw [h0]
      simp only [Nat.zero_ne_one,decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      rw [h0,Nat.mul_zero,Nat.zero_add] at hdm; exact hdm
    · rw [h1]
      simp only [decide_true,↓reduceIte]
      rw [h1,Nat.mul_one] at hdm; exact (Nat.add_comm _ _).trans hdm
noncomputable def zw7 {ι:Type*} (s:Finset ι) (b n:ℕ) (g:ι → ℕ → ℕ) :
    ∑ t ∈ s,word b n (g t) = word b n (fun i =>∑ t ∈ s,g t i):=by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    symm; apply Finset.sum_eq_zero; intro i _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,ih,Z2]
    apply sum_congr rfl; intro i _; dsimp only; rw [Finset.sum_insert ha]
noncomputable def zri {w:ℕ} (hw:0 < w) (f:ℕ → ℕ)
    (hf:∀ i < 2^17,f i < 2^w) :
    EG w 17 (word (2^w) (2^17) f) 0 =
      word (2^w) (2^17) (fun i =>i*f i):=by
  have hgen:∀ k (acc:ℕ),k ≤ 17 →
      EG w k (word (2^w) (2^17) f) acc =
        acc + ∑ t ∈ range k,word (2^w) (2^17) (fun i =>(if i.testBit (16 - t) then 2^(16 - t) else 0)*f i):=by
    intro k
    induction k with
    | zero =>intro acc _; simp [EG]
    | succ k ih =>
      intro acc hk
      rw [EG,bindN_eq,bindN_eq,ih _ (by omega),sum_range_succ]
      simp only [Zg,ZN,ZP,Qy]
      rw [zl8 hw (by omega) f hf,Nat.shiftLeft_eq,ZQ]
      have hterm:word (2^w) (2^17) (fun i =>(if i.testBit (16 - k) then f i else 0)*2^(16 - k)) =
          word (2^w) (2^17) (fun i =>(if i.testBit (16 - k) then 2^(16 - k) else 0)*f i):=by
        apply sum_congr rfl; intro i _; dsimp only
        by_cases hb:i.testBit (16 - k) = true
        · rw [if_pos hb,if_pos hb,Nat.mul_comm (f i)]
        · rw [if_neg hb,if_neg hb]; simp
      rw [hterm,Nat.add_assoc]
      exact congrArg (acc + ·) (Nat.add_comm _ _)
  rw [hgen 17 0 le_rfl,Nat.zero_add,zw7]
  apply sum_congr rfl; intro i hi
  dsimp only
  refine congrArg (· * (2^w)^i) ?_
  rw [← Finset.sum_mul]
  refine congrArg (· * f i) ?_
  have hbij:∑ t ∈ range 17,(if i.testBit (16 - t) then 2^(16 - t) else 0) =
      ∑ b ∈ range 17,(if i.testBit b then 2^b else 0):=by
    apply Finset.sum_bij (fun t _ =>16 - t)
    · intro t ht; exact mem_range.mpr (by have:=mem_range.mp ht; omega)
    · intro t1 ht1 t2 ht2 heq; have:=mem_range.mp ht1; have:=mem_range.mp ht2; omega
    · intro b hb; exact ⟨16 - b,mem_range.mpr (by have:=mem_range.mp hb; omega),by have:=mem_range.mp hb; omega⟩
    · intro _ _; rfl
  rw [hbij,zuj i 17 (mem_range.mp hi)]
noncomputable def VB (w k x:ℕ):ℕ :=
  Nat.land x (Nat.sub (Nat.shiftLeft 1 (Nat.mul w k)) 1)
noncomputable def zfB (w n k hiVal x:ℕ):ℕ :=
  Nat.add (VB w k x) (Nat.shiftLeft (Nat.mul (zm w (Nat.sub n k)) hiVal) (Nat.mul w k))
noncomputable def IE {w n k:ℕ} (hw:0 < w) (hk:k ≤ n) (f:ℕ → ℕ)
    (hf:∀ i < n,f i < 2^w) :
    VB w k (word (2^w) n f) = word (2^w) n (fun i =>if i < k then f i else 0):=by
  have heq:n = k+(n - k):=by omega
  have hlo:=QD (2^w) k f (Nat.two_pow_pos w) (fun i hi =>hf i (by omega))
  unfold VB
  change word (2^w) n f &&& ((1 <<< (w*k)) - 1) = _
  rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  conv_lhs =>rw [heq,Words.split]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo,Z9 hk]
noncomputable def zq3 {w n k hiVal:ℕ} (hw:0 < w) (hk:k ≤ n) (f:ℕ → ℕ)
    (hf:∀ i < n,f i < 2^w) :
    zfB w n k hiVal (word (2^w) n f) =
      word (2^w) n (fun i =>if i < k then f i else hiVal):=by
  have heq:n = k+(n - k):=by omega
  unfold zfB
  change VB w k (word (2^w) n f)+((zm w (n - k)*hiVal) <<< (w*k)) = _
  rw [IE hw hk f hf,QG w (n - k) hw,ZQ,Nat.shiftLeft_eq,pow_mul]
  conv_rhs =>rw [heq,Words.split]
  have h1:word (2^w) n (fun i =>if i < k then f i else 0) = word (2^w) k f:=(Z9 hk f).symm
  have h2:word (2^w) k (fun i =>if i < k then f i else hiVal) = word (2^w) k f :=
    sum_congr rfl fun i hi =>by simp [mem_range.mp hi]
  have h3:word (2^w) (n - k) (fun j =>if k+j < k then f (k+j) else hiVal) =
      word (2^w) (n - k) (fun _ =>1*hiVal) :=
    sum_congr rfl fun j _ =>by simp
  rw [h1,h2,h3,Nat.mul_comm _ ((2^w)^k)]
end ShiftPack
end
section
namespace FastMoeb
open LogShort
open scoped ArithmeticFunction.Moebius
noncomputable def W11:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31]
noncomputable def P17:List ℕ:=[37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107]
noncomputable def JX:List ℕ → ℕ → ℕ
  | [],_ =>0
  | p :: ps,d =>if Nat.beq (Nat.mod d p) 0 then p else JX ps d
noncomputable def IZ (d:ℕ):ℤ :=
  if !Nat.beq (JX W11 d) 0 then 0
  else if Nat.beq d 1 then 1
  else
    Words.zb (JX P17 d) fun p =>
    if Nat.beq p 0 then -1
    else if Nat.beq d p then -1
    else if Nat.beq (Nat.mod d (Nat.mul p p)) 0 then 0
    else 1
noncomputable def zt3:∀ p ∈ List.range 37,Nat.Prime p → p ∣ zh:=by
  decide +kernel
noncomputable def zrb:∀ p ∈ List.range 109,37 ≤ p → Nat.Prime p → p ∈ P17:=by
  decide +kernel
noncomputable def zej:∀ p ∈ P17,Nat.Prime p ∧ 37 ≤ p:=by
  decide +kernel
noncomputable def zel:∀ p ∈ W11,Nat.Prime p ∧ p ∣ zh:=by
  decide +kernel
noncomputable def zl1:W11.prod = zh:=by decide
noncomputable def zgW {l:List ℕ} {d:ℕ} (Qo:∀ p ∈ l,0 < p) (h:JX l d = 0) :
    ∀ p ∈ l,¬ p ∣ d:=by
  induction l with
  | nil =>intro p hp; cases hp
  | cons q qs ih =>
    unfold JX at h
    by_cases hd:Nat.beq (Nat.mod d q) 0 = true
    · rw [hd,if_pos rfl] at h
      have hq0:0 < q:=Qo q List.mem_cons_self
      omega
    · have hbf:Nat.beq (Nat.mod d q) 0 = false:=Bool.eq_false_iff.mpr hd
      rw [hbf,if_neg Bool.false_ne_true] at h
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · intro hdvd
        exact hd (by change Nat.beq (d % p) 0 = true; rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl)
      · exact ih (fun r hr =>Qo r (List.mem_cons_of_mem _ hr)) h p hp'
noncomputable def zgV {l:List ℕ} {d:ℕ} (Qo:∀ p ∈ l,0 < p) (h:JX l d ≠ 0) :
    JX l d ∈ l ∧ JX l d ∣ d:=by
  induction l with
  | nil =>simp [JX] at h
  | cons q qs ih =>
    unfold JX at h ⊢
    by_cases hd:Nat.beq (Nat.mod d q) 0 = true
    · rw [hd,if_pos rfl]
      exact ⟨List.mem_cons_self,Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)⟩
    · have hbf:Nat.beq (Nat.mod d q) 0 = false:=Bool.eq_false_iff.mpr hd
      rw [hbf,if_neg Bool.false_ne_true] at h ⊢
      have hrec:=ih (fun r hr =>Qo r (List.mem_cons_of_mem _ hr)) h
      exact ⟨List.mem_cons_of_mem _ hrec.1,hrec.2⟩
noncomputable def zgX (d:ℕ):JX W11 d = 0 ↔ d.Coprime zh:=by
  have Qo:∀ p ∈ W11,0 < p:=fun p hp =>(zel p hp).1.pos
  constructor
  · intro h0
    have hnd:=zgW Qo h0
    rw [← zl1]
    have haux:∀ l:List ℕ,(∀ p ∈ l,Nat.Prime p) → (∀ p ∈ l,¬ p ∣ d) → d.Coprime l.prod:=by
      intro l
      induction l with
      | nil =>intro _ _; simp
      | cons p ps ih =>
        intro hpr hno
        rw [List.prod_cons,Nat.coprime_mul_iff_right]
        exact ⟨Nat.coprime_comm.mpr ((hpr p List.mem_cons_self).coprime_iff_not_dvd.mpr (hno p List.mem_cons_self)),
          ih (fun r hr =>hpr r (List.mem_cons_of_mem _ hr)) (fun r hr =>hno r (List.mem_cons_of_mem _ hr))⟩
    exact haux W11 (fun p hp =>(zel p hp).1) hnd
  · intro Yf
    by_contra hne
    obtain ⟨hmem,hdvd⟩:=zgV Qo hne
    obtain ⟨hpr,hwd⟩:=zel _ hmem
    have h1:=Nat.dvd_gcd hdvd hwd
    rw [Yf.gcd_eq_one] at h1
    exact hpr.ne_one (Nat.eq_one_of_dvd_one h1)
noncomputable def zjx {n:ℕ} (hn:2 ≤ n) (hc:n.Coprime zh):37 ≤ n.minFac:=by
  have hp:n.minFac.Prime:=Nat.minFac_prime (by omega)
  have hd:n.minFac ∣ n:=Nat.minFac_dvd n
  by_contra! hlt
  have hw:n.minFac ∣ zh:=zt3 n.minFac (List.mem_range.mpr hlt) hp
  have h1:=Nat.dvd_gcd hd hw
  rw [hc.gcd_eq_one] at h1
  exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
noncomputable def znI {d:ℕ} (hd:d ≤ 11880) :
    IZ d = if d.Coprime zh then μ d else 0:=by
  unfold IZ
  by_cases hc:d.Coprime zh
  · have hw0:JX W11 d = 0:=(zgX d).mpr hc
    have hbeqw:Nat.beq (JX W11 d) 0 = true:=by rw [hw0]; rfl
    rw [hbeqw,Bool.not_true,if_neg Bool.false_ne_true,ite_eq_left hc]
    by_cases hd0:d = 0
    · subst hd0; exfalso; exact absurd hc (by decide)
    by_cases hd1:d = 1
    · subst hd1; simp
    have hbeq1:Nat.beq d 1 = false:=Bool.eq_false_iff.mpr (fun h =>hd1 (Nat.eq_of_beq_eq_true h))
    rw [hbeq1,if_neg Bool.false_ne_true,Words.bindN_eq]
    have hd2:2 ≤ d:=by omega
    by_cases hp0:JX P17 d = 0
    · have hbeq0:Nat.beq (JX P17 d) 0 = true:=by rw [hp0]; rfl
      rw [hbeq0,if_pos rfl]
      have hge37:=zjx hd2 hc
      have hge109:109 ≤ d.minFac:=by
        by_contra! hlt
        have hmem:=zrb d.minFac (List.mem_range.mpr hlt) hge37 (Nat.minFac_prime (by omega))
        have hnd:=zgW (fun r hr =>(zej r hr).1.pos) hp0 d.minFac hmem
        exact hnd (Nat.minFac_dvd d)
      have hpr:d.Prime:=by
        by_contra hnp
        have hsq:=Nat.minFac_sq_le_self (by omega) hnp
        nlinarith
      exact (ArithmeticFunction.moebius_apply_prime hpr).symm
    · have hbeqf:Nat.beq (JX P17 d) 0 = false :=
        Bool.eq_false_iff.mpr (fun h =>hp0 (Nat.eq_of_beq_eq_true h))
      rw [hbeqf,if_neg Bool.false_ne_true]
      set p:=JX P17 d
      have ⟨hpmem,hpdvd⟩:=zgV (fun r hr =>(zej r hr).1.pos) hp0
      have ⟨hpPr,hp37⟩:=zej p hpmem
      by_cases hdp:d = p
      · have hbeqp:Nat.beq d p = true:=by rw [hdp]; exact Nat.beq_refl p
        rw [hbeqp,if_pos rfl,hdp]
        exact (ArithmeticFunction.moebius_apply_prime hpPr).symm
      · have hbeqp:Nat.beq d p = false :=
          Bool.eq_false_iff.mpr (fun h =>hdp (Nat.eq_of_beq_eq_true h))
        rw [hbeqp,if_neg Bool.false_ne_true]
        by_cases hsq:p*p ∣ d
        · have hbeqs:Nat.beq (Nat.mod d (Nat.mul p p)) 0 = true:=by
            change Nat.beq (d % (p*p)) 0 = true
            rw [Nat.mod_eq_zero_of_dvd hsq]; rfl
          rw [hbeqs,if_pos rfl]
          have hnsf:¬ Squarefree d:=fun hsf =>hpPr.not_isUnit (hsf p hsq)
          exact (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf).symm
        · have hbeqs:Nat.beq (Nat.mod d (Nat.mul p p)) 0 = false :=
            Bool.eq_false_iff.mpr (fun h =>hsq (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)))
          rw [hbeqs,if_neg Bool.false_ne_true]
          obtain ⟨q,hq_eq⟩:=hpdvd
          have hq2:2 ≤ q:=by
            by_contra! hq1
            have:q = 0 ∨ q = 1:=by omega
            rcases this with rfl | rfl <;> simp at hq_eq <;> omega
          have hqle:q ≤ 321:=by nlinarith
          have hqc:q.Coprime zh:=hc.coprime_dvd_left ⟨p,by rw [Nat.mul_comm,← hq_eq]⟩
          have hq37:=zjx hq2 hqc
          have hqPr:q.Prime:=by
            by_contra hnp
            have hqsq:=Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have hpq_ne:p ≠ q:=by
            rintro rfl; exact hsq ⟨1,by rw [hq_eq,mul_one]⟩
          have hpq_cop:p.Coprime q:=(hpPr.coprime_iff_not_dvd).mpr fun hdq =>
            hpq_ne ((hqPr.eq_one_or_self_of_dvd p hdq).resolve_left hpPr.ne_one)
          rw [hq_eq,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpq_cop,
            ArithmeticFunction.moebius_apply_prime hpPr,ArithmeticFunction.moebius_apply_prime hqPr]
          norm_num
  · have hwn0:JX W11 d ≠ 0:=fun h0 =>hc ((zgX d).mp h0)
    have hbeqw:Nat.beq (JX W11 d) 0 = false :=
      Bool.eq_false_iff.mpr (fun h =>hwn0 (Nat.eq_of_beq_eq_true h))
    rw [hbeqw,Bool.not_false,if_pos rfl,ite_eq_right hc]
end FastMoeb
end
section
namespace Center
open Finset Edges Boxes LogShort Long SharpLong CoarseShort ScanData Grid
open scoped ArithmeticFunction.Moebius
abbrev R:ℕ:=49152
abbrev F:ℕ:=17592186044416
abbrev S2:ℕ:=65536
abbrev B:ℕ:=128000000
abbrev lbB:ℕ:=917546
abbrev QJ:ℕ:=36893488147419103232
abbrev Vc:ℕ:=18014398509481984
abbrev Yc:ℕ:=295147905179352825856
abbrev Zm:ℕ:=4951760157141521099596496896
abbrev Ux:ℕ:=77610503207071516431601816
abbrev Jc:ℕ:=77610503207071516431601817
abbrev Jd:ℕ:=1184242297471184027582
abbrev Kv:ℕ:=44565841414273689896368472064
abbrev Q3:ℕ:=20643840
abbrev V5:ℕ:=12875563008000
abbrev UO:ℕ:=1648072065024000000000
noncomputable def KB (p B x:ℕ):=(VO B x).filter (fun d =>p ∣ d)
noncomputable def zdd {q B x:ℕ} (hq:q ∣ zh^6) :
    Vu q B x = VO B x:=by
  ext d; simp only [Vu,VO,mem_filter]
  constructor
  · rintro ⟨h,_⟩; exact h
  · intro h; exact ⟨h,(h.2.pow_right 6).coprime_dvd_right hq⟩
noncomputable def zgO {p B x:ℕ} (hp:p.Prime) :
    VO B x = Vu p B x ∪ KB p B x ∧ Disjoint (Vu p B x) (KB p B x):=by
  constructor
  · ext d; simp only [Vu,KB,mem_union,mem_filter]
    have Yf:d.Coprime p ↔ ¬ p ∣ d:=Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  · rw [Finset.disjoint_left]; intro d h1 h2
    have hc:=(mem_filter.mp h1).2
    have hd:=(mem_filter.mp h2).2
    exact (Nat.coprime_comm.trans hp.coprime_iff_not_dvd).mp hc hd
noncomputable def VJ (D:Finset ℕ):Box :=
  sum D (fun d =>za1 ((F:ℤ)*μ d) d)
noncomputable def FQ (D:Finset ℕ):Box :=
  sum D (fun d =>times (μ d) (zaR d))
noncomputable def EF (D:Finset ℕ):ℤ:=∑ d ∈ D,μ d
noncomputable def IR (D:Finset ℕ):Box :=
  add (times (EF D) ⟨(lbB:ℤ) - R,(lbB:ℤ)+1 - R⟩) (FQ D)
noncomputable def Blo (D:Finset ℕ):ℤ :=
  ((UO:ℤ)*(IR D).lo)/(zh:ℤ)
noncomputable def Bhi (D:Finset ℕ):ℤ :=
  -((-((UO:ℤ)*(IR D).hi))/(zh:ℤ))
noncomputable def Jh (D:Finset ℕ):ℕ :=
  (D.filter (fun d =>μ d ≠ 0)).card
noncomputable def zkU (D:Finset ℕ) (B₀ x:ℕ) (hB:0 < B₀) (Qo:∀ d ∈ D,0 < d) :
    ∑ d ∈ D,(μ d:ℝ)*Y1 B₀ x d =
      (x:ℝ)*(Real.log x - 1)*(∑ d ∈ D,(μ d:ℝ)/d) -
      (B₀:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B₀ - 1) +
        ∑ d ∈ D,(μ d:ℝ)*Real.log d):=by
  calc
    _ = ∑ d ∈ D,((x:ℝ)*(Real.log x - 1)*((μ d:ℝ)/d) -
        (B₀:ℝ)*((μ d:ℝ)*(Real.log B₀ - 1)+(μ d:ℝ)*Real.log d)):=by
      apply sum_congr rfl; intro d hd
      have hp:=Qo d hd
      rw [Y1,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hB.ne')]
      ring
    _ = _:=by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
noncomputable def zb9 (D:Finset ℕ) (Qo:∀ d ∈ D,0 < d) :
    Contains (VJ D) ((F:ℝ) * ∑ d ∈ D,(μ d:ℝ)/d):=by
  have z:=sum_ok D (fun d hd =>zsi ((F:ℤ)*μ d) (Qo d hd))
  rw [Finset.mul_sum]
  simpa only [VJ,Int.cast_mul,Int.cast_natCast,mul_div_assoc] using z
noncomputable def zmg (D:Finset ℕ) (Qo:∀ d ∈ D,0 < d) :
    Contains (IR D) ((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) +
      ∑ d ∈ D,(μ d:ℝ)*Real.log d)):=by
  have hlb:Contains ⟨(lbB:ℤ) - R,(lbB:ℤ)+1 - R⟩ ((R:ℝ)*(Real.log B - 1)):=by
    have hlogB:=zi8 (n:=B) (by decide)
    unfold zaR at hlogB
    rw [show YP B = lbB from IntegerBin.at_top] at hlogB
    simp only [Contains,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one] at hlogB ⊢
    have zbS:(R:ℝ) = 49152:=by norm_num [R]
    rw [zbS]
    constructor <;> linarith only [hlogB.1,hlogB.2]
  have hlogD:Contains (FQ D) ((R:ℝ) * ∑ d ∈ D,(μ d:ℝ)*Real.log d):=by
    have z:=sum_ok D (fun d hd =>times_ok (μ d) (zi8 (Qo d hd)))
    rw [Finset.mul_sum]
    unfold FQ
    convert z using 1
    apply sum_congr rfl; intro d _; ring
  have hmu:=times_ok (EF D) hlb
  have Po:=zl6 hmu hlogD
  unfold IR
  convert Po using 1
  simp only [EF,Int.cast_sum]
  ring
noncomputable def zge (D:Finset ℕ) (Qo:∀ d ∈ D,0 < d) :
    (Blo D:ℝ) ≤ (420*(zO:ℝ)*B/zh) *
      ((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)) ∧
    (420*(zO:ℝ)*B/zh) *
      ((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)) ≤ (Bhi D:ℝ):=by
  have hw:(0:ℝ) < zh:=by norm_num [zh]
  have hwb:(0:ℤ) < zh:=by decide
  have hb:=zmg D Qo
  have hdiv_lo:(Blo D:ℝ)*zh ≤ (UO:ℝ)*((IR D).lo:ℝ):=by
    exact_mod_cast Int.ediv_mul_le ((UO:ℤ)*(IR D).lo) hwb.ne'
  have hdiv_hi:(UO:ℝ)*((IR D).hi:ℝ) ≤ (Bhi D:ℝ)*zh:=by
    have h1:=Int.ediv_mul_le (-((UO:ℤ)*(IR D).hi)) hwb.ne'
    have h2:(UO:ℤ)*(IR D).hi ≤ Bhi D*(zh:ℤ):=by
      unfold Bhi; linarith only [h1]
    exact_mod_cast h2
  have hc_pos:(0:ℝ) ≤ UO:=by positivity
  have hmul_lo:=mul_le_mul_of_nonneg_left hb.1 hc_pos
  have hmul_hi:=mul_le_mul_of_nonneg_left hb.2 hc_pos
  have heq:(420*(zO:ℝ)*B/zh) *
      ((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)) =
      (UO:ℝ)*((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d))/zh:=by
    dsimp [UO,zO,B]; ring
  rw [heq]
  constructor
  · exact (le_div_iff₀ hw).mpr (hdiv_lo.trans hmul_lo)
  · exact (div_le_iff₀ hw).mpr (hmul_hi.trans hdiv_hi)
noncomputable def zgj {x j xllo xlhi:ℕ} (hj:R ≤ j)
    (hlog:(j:ℝ)/R ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ (j:ℝ)/R+1/((R:ℝ)*S2))
    (hlo:xllo*zh ≤ V5*x*(j - R))
    (hhi:V5*x*(S2*(j - R)+1) ≤ xlhi*(S2*zh)) :
    (xllo:ℝ) ≤ (420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1) ∧
    (420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1) ≤ (xlhi:ℝ):=by
  have hw:(0:ℝ) < zh:=by norm_num [zh]
  have hS2:(0:ℝ) < S2:=by norm_num [S2]
  have hR:(0:ℝ) < R:=by norm_num [R]
  have Qm:((j - R:ℕ):ℝ) = (j:ℝ) - R:=by rw [Nat.cast_sub hj]
  have hloR:(xllo:ℝ)*zh ≤ (V5:ℝ)*x*((j:ℝ) - R):=by
    rw [← Qm]; exact_mod_cast hlo
  have hhiR:(V5:ℝ)*x*((S2:ℝ)*((j:ℝ) - R)+1) ≤ (xlhi:ℝ)*(S2*zh):=by
    rw [← Qm]; exact_mod_cast hhi
  have hlog1:((j:ℝ) - R) ≤ (R:ℝ)*(Real.log x - 1):=by
    have:=mul_le_mul_of_nonneg_left hlog.1 hR.le
    rw [mul_div_cancel₀ _ hR.ne'] at this; linarith only [this]
  have hlog2:(S2:ℝ)*(R:ℝ)*(Real.log x - 1) ≤ (S2:ℝ)*((j:ℝ) - R)+1:=by
    have ziN:(0:ℝ) < (R:ℝ)*S2:=mul_pos hR hS2
    have:=mul_le_mul_of_nonneg_left hlog.2 ziN.le
    rw [mul_add,mul_div_cancel₀ _ ziN.ne'] at this
    have h1:((R:ℝ)*S2)*((j:ℝ)/R) = (S2:ℝ)*j:=by field_simp [hR.ne']
    rw [h1] at this; linarith only [this]
  have hcx:(0:ℝ) ≤ (V5:ℝ)*x:=by positivity
  have heq:(420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1) =
      ((V5:ℝ)*x*((R:ℝ)*(Real.log x - 1)))/zh:=by
    dsimp [V5,zO]; ring
  rw [heq]
  constructor
  · apply (le_div_iff₀ hw).mpr
    exact hloR.trans (mul_le_mul_of_nonneg_left hlog1 hcx)
  · apply (div_le_iff₀ hw).mpr
    have h1:=mul_le_mul_of_nonneg_left hlog2 hcx
    have h2:(V5:ℝ)*x*((S2:ℝ)*(R:ℝ)*(Real.log x - 1)) ≤ (xlhi:ℝ)*(S2*zh) :=
      h1.trans hhiR
    have h3:(S2:ℝ)*((V5:ℝ)*x*((R:ℝ)*(Real.log x - 1))) ≤ (S2:ℝ)*((xlhi:ℝ)*zh):=by
      linarith only [h2]
    exact le_of_mul_le_mul_left h3 hS2
noncomputable def znH (D:Finset ℕ) {x j xllo xlhi:ℕ}
    (Qo:∀ d ∈ D,0 < d) (hj:R ≤ j) (hil:0 ≤ (VJ D).lo)
    (hlog:(j:ℝ)/R ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ (j:ℝ)/R+1/((R:ℝ)*S2))
    (hlo:xllo*zh ≤ V5*x*(j - R))
    (hhi:V5*x*(S2*(j - R)+1) ≤ xlhi*(S2*zh)) :
    let il:=(VJ D).lo.toNat
    let iu:=(VJ D).hi.toNat
    (((xllo*il)/F:ℕ):ℝ) - (Bhi D:ℝ) ≤
      (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
    (420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤
      (((xlhi*iu+(F - 1))/F:ℕ):ℝ) - (Blo D:ℝ):=by
  intro il iu
  have hXL:=zgj hj hlog hlo hhi
  have Iy:=zb9 D Qo
  have zbK:=zge D Qo
  have hiu_nn:0 ≤ (VJ D).hi:=hil.trans (by exact_mod_cast Iy.1.trans Iy.2)
  have hil_eq:(il:ℝ) = ((VJ D).lo:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hil
  have hiu_eq:(iu:ℝ) = ((VJ D).hi:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hiu_nn
  have hF:(0:ℝ) < F:=by norm_num [F]
  have zfi:(((xllo*il)/F:ℕ):ℝ) ≤
      (420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)*(∑ d ∈ D,(μ d:ℝ)/d):=by
    have hd:(((xllo*il)/F:ℕ):ℝ)*F ≤ (xllo:ℝ)*il:=by
      exact_mod_cast Nat.div_mul_le_self (xllo*il) F
    have hm:(xllo:ℝ)*il ≤ ((420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)) *
        ((F:ℝ) * ∑ d ∈ D,(μ d:ℝ)/d):=by
      rw [hil_eq]
      exact mul_le_mul hXL.1 Iy.1 (by exact_mod_cast hil) (le_trans (Nat.cast_nonneg _) hXL.1)
    apply le_of_mul_le_mul_right _ hF
    linarith only [hd,hm]
  have zfh:(420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)*(∑ d ∈ D,(μ d:ℝ)/d) ≤
      (((xlhi*iu+(F - 1))/F:ℕ):ℝ):=by
    have hd:(xlhi:ℝ)*iu ≤ (((xlhi*iu+(F - 1))/F:ℕ):ℝ)*F:=by
      have h1:xlhi*iu ≤ ((xlhi*iu+(F - 1))/F)*F:=by
        have hdm:=Nat.div_add_mod (xlhi*iu+(F - 1)) F
        have hrm:=Nat.mod_lt (xlhi*iu+(F - 1)) (by decide:0 < F)
        rw [Nat.mul_comm] at hdm; omega
      exact_mod_cast h1
    have hsum_nn:0 ≤ (F:ℝ) * ∑ d ∈ D,(μ d:ℝ)/d:=le_trans (by exact_mod_cast hil) Iy.1
    have hm:((420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)) *
        ((F:ℝ) * ∑ d ∈ D,(μ d:ℝ)/d) ≤ (xlhi:ℝ)*iu:=by
      rw [hiu_eq]
      exact mul_le_mul hXL.2 Iy.2 hsum_nn (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_right _ hF
    linarith only [hd,hm]
  rw [zkU D B x (by decide) Qo]
  have hmul_sub:(420*(R:ℝ)*zO/zh) *
      ((x:ℝ)*(Real.log x - 1)*(∑ d ∈ D,(μ d:ℝ)/d) -
        (B:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)) =
      (420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)*(∑ d ∈ D,(μ d:ℝ)/d) -
      (420*(zO:ℝ)*B/zh) *
        ((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)):=by ring
  rw [hmul_sub]
  exact ⟨by linarith only [zfi,zbK.2],by linarith only [zfh,zbK.1]⟩
noncomputable def znG (D:Finset ℕ) {x j xllo xlhi:ℕ}
    (Qo:∀ d ∈ D,0 < d) (hj:R ≤ j) (hiu:(VJ D).hi ≤ 0)
    (hlog:(j:ℝ)/R ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ (j:ℝ)/R+1/((R:ℝ)*S2))
    (hlo:xllo*zh ≤ V5*x*(j - R))
    (hhi:V5*x*(S2*(j - R)+1) ≤ xlhi*(S2*zh)) :
    let aiu:=(-(VJ D).hi).toNat
    let ail:=(-(VJ D).lo).toNat
    (((xllo*aiu)/F:ℕ):ℝ)+(Blo D:ℝ) ≤
      -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ∧
    -(420*(R:ℝ)*zO/zh) * ∑ d ∈ D,(μ d:ℝ)*Y1 B x d ≤
      (((xlhi*ail+(F - 1))/F:ℕ):ℝ)+(Bhi D:ℝ):=by
  intro aiu ail
  have hXL:=zgj hj hlog hlo hhi
  have Iy:=zb9 D Qo
  have zbK:=zge D Qo
  have hil_np:(VJ D).lo ≤ 0:=(by exact_mod_cast Iy.1.trans Iy.2:(VJ D).lo ≤ (VJ D).hi).trans hiu
  have haiu_eq:(aiu:ℝ) = -((VJ D).hi:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -(VJ D).hi by omega)
  have hail_eq:(ail:ℝ) = -((VJ D).lo:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -(VJ D).lo by omega)
  have hF:(0:ℝ) < F:=by norm_num [F]
  have hneg_lo:(aiu:ℝ) ≤ (F:ℝ)*(-(∑ d ∈ D,(μ d:ℝ)/d)):=by rw [haiu_eq]; linarith only [Iy.2]
  have hneg_hi:(F:ℝ)*(-(∑ d ∈ D,(μ d:ℝ)/d)) ≤ (ail:ℝ):=by rw [hail_eq]; linarith only [Iy.1]
  have zfi:(((xllo*aiu)/F:ℕ):ℝ) ≤
      (420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)*(-(∑ d ∈ D,(μ d:ℝ)/d)):=by
    have hd:(((xllo*aiu)/F:ℕ):ℝ)*F ≤ (xllo:ℝ)*aiu:=by
      exact_mod_cast Nat.div_mul_le_self (xllo*aiu) F
    have hm:=mul_le_mul hXL.1 hneg_lo (Nat.cast_nonneg aiu) (le_trans (Nat.cast_nonneg _) hXL.1)
    apply le_of_mul_le_mul_right _ hF
    linarith only [hd,hm]
  have zfh:(420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)*(-(∑ d ∈ D,(μ d:ℝ)/d)) ≤
      (((xlhi*ail+(F - 1))/F:ℕ):ℝ):=by
    have hd:(xlhi:ℝ)*ail ≤ (((xlhi*ail+(F - 1))/F:ℕ):ℝ)*F:=by
      have h1:xlhi*ail ≤ ((xlhi*ail+(F - 1))/F)*F:=by
        have hdm:=Nat.div_add_mod (xlhi*ail+(F - 1)) F
        have hrm:=Nat.mod_lt (xlhi*ail+(F - 1)) (by decide:0 < F)
        rw [Nat.mul_comm] at hdm; omega
      exact_mod_cast h1
    have hnn:0 ≤ (F:ℝ)*(-(∑ d ∈ D,(μ d:ℝ)/d)):=le_trans (Nat.cast_nonneg aiu) hneg_lo
    have hm:=mul_le_mul hXL.2 hneg_hi hnn (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_right _ hF
    linarith only [hd,hm]
  rw [zkU D B x (by decide) Qo]
  have hmul_sub:-(420*(R:ℝ)*zO/zh) *
      ((x:ℝ)*(Real.log x - 1)*(∑ d ∈ D,(μ d:ℝ)/d) -
        (B:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)) =
      (420*(R:ℝ)*zO/zh)*(x:ℝ)*(Real.log x - 1)*(-(∑ d ∈ D,(μ d:ℝ)/d)) +
      (420*(zO:ℝ)*B/zh) *
        ((R:ℝ)*((∑ d ∈ D,(μ d:ℝ))*(Real.log B - 1) + ∑ d ∈ D,(μ d:ℝ)*Real.log d)):=by ring
  rw [hmul_sub]
  exact ⟨by linarith only [zfi,zbK.1],by linarith only [zfh,zbK.2]⟩
noncomputable def JQ (q:ℕ):Bool :=
  q == 37 || q == 41 || q == 43 || q == 47 || q == 53 || q == 59 || q == 61 || q == 67
noncomputable def Qp (q:ℕ):Bool :=
  q == 17 || q == 19 || q == 21 || q == 23 || q == 25 || q == 27 || q == 29 || q == 31 || q == 33
noncomputable def zQ (q:ℕ):ℕ:=if JQ q then q*(q - 1) else q.totient
noncomputable def KK (q:ℕ):ℕ:=if JQ q then q else 1
noncomputable def VW (q:ℕ):ℕ:=if JQ q then q - 1 else 1
noncomputable def VK (q:ℕ):ℕ:=if JQ q then QJ+Vc else QJ
noncomputable def Ja (q:ℕ):ℕ:=if Qp q then 1 else 0
noncomputable def effMod_props {q:ℕ} (hq:EffMod q) :
    0 < q ∧ 0 < q.totient ∧ 0 < zQ q ∧
    zQ q = KK q*q.totient ∧
    zQ q = VW q*Y7 q ∧
    (JQ q = true → q.Prime) ∧
    (JQ q = false → q ∣ zh^6):=by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel
noncomputable def zkb {q a j_l j_u n:ℕ} (hq:EffMod q)
    (ha:a < q) (hc:a.Coprime q)
    (hjl_lo:1120768 ≤ j_l) (hju_hi:j_u ≤ 1378559) (hst:j_l < j_u)
    (hn_lo:Tiles.edge j_l ≤ n) (hn_hi:n ≤ Tiles.edge j_u)
    {bud_l gLo_l gHi_u nzJ_l nzJ_u sLoNat sHiNat:ℕ}
    (hbud:bud_l*(2*(j_u+1)) ≤ R*R*Tiles.edge j_l)
    (hgLo:(gLo_l:ℝ) - (VK q:ℝ) ≤
      (420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B (Tiles.edge j_l),(μ d:ℝ)*Y1 B (Tiles.edge j_l) d)
    (hgHi:(420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B (Tiles.edge j_u),(μ d:ℝ)*Y1 B (Tiles.edge j_u) d ≤
      (gHi_u:ℝ) - (VK q:ℝ))
    (hnz_l:(JI q B (Tiles.edge j_l)).card*(j_l+1) = nzJ_l)
    (hnz_u:(JI q B (Tiles.edge j_u)).card*(j_u+1) = nzJ_u)
    (hsLo:(sLoNat:ℝ) - (Yc:ℝ) ≤
      (420*(R:ℝ)) * ∑ k ∈ (range (Tiles.edge j_l+1)).filter (fun k =>k % q = a % q),WheelCert.short B k)
    (hsHi:(420*(R:ℝ)) * ∑ k ∈ (range (Tiles.edge j_u+1)).filter (fun k =>k % q = a % q),WheelCert.short B k ≤
      (sHiNat:ℝ) - (Yc:ℝ))
    (hcheck_lo :
      Zm+zQ q*Yc+VW q*VK q+Q3*KK q*Tiles.edge j_u +
        420*zQ q*Y6 q*nzJ_l+420*zQ q*Ja q*(j_u+1) ≤
      Zm+zQ q*sLoNat+VW q*gLo_l+zQ q*bud_l)
    (hcheck_hi :
      Zm+zQ q*sHiNat+VW q*gHi_u+420*zQ q*Y6 q*nzJ_u +
        420*11*zQ q*(j_u+1)+420*zQ q*Ja q*(j_u+1) ≤
      Zm+zQ q*Yc+VW q*VK q+Q3*KK q*Tiles.edge j_l +
        zQ q*bud_l) :
    if Qp q then
      |psi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log (n:ℝ)) - Real.log (n:ℝ)
    else
      |psi q a n - (n:ℝ)/q.totient| ≤ (n:ℝ)/(840*Real.log (n:ℝ)):=by
  obtain ⟨hq0,hφ0,hsS0,hSX,hSG,_,_⟩:=effMod_props hq
  obtain ⟨hden,hep,hD⟩:=ScanData.wheel_data hq
  set l:=Tiles.edge j_l
  set u:=Tiles.edge j_u
  have hpass_l:Tiles.passes (j_l/Tiles.tileSize) = true :=
    TilesChecked.allValid (j_l/Tiles.tileSize) (Nat.zero_le _) (by dsimp [Tiles.tileSize]; omega)
  have hpass_u:Tiles.passes (j_u/Tiles.tileSize) = true :=
    TilesChecked.allValid (j_u/Tiles.tileSize) (Nat.zero_le _) (by dsimp [Tiles.tileSize]; omega)
  have he_min:7000000000 ≤ Tiles.edge 1120768:=by decide +kernel
  have he_max:Tiles.edge 1378559 ≤ 1516000000000:=by decide +kernel
  have hl_ge:7000000000 ≤ l:=by
    have hle:Tiles.edge 1120768 ≤ l:=by
      have hpos_l:0 < l:=by
        by_contra! hz; have hl0:l = 0:=by omega
        have:1 ≤ Tiles.edge j_l:=by
          have:=TilesChecked.cutoff (by omega:j_l ≤ 1378559) (by decide:0 < 1)
          by_contra! hlt
          have:Tiles.edge j_l = 0:=by omega
          have:=(Tiles.le_index hpass_l (by decide:0 < 1)).mp (by omega)
          have hlb1:YP 1 = 0:=by
            have h:=IT (n:=1) (by decide)
            simp only [Nat.cast_one,Real.log_one,mul_zero] at h
            have:(YP 1:ℝ) ≤ 0:=by linarith only [h.1]
            exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
          omega
        omega
      have hlj:j_l ≤ YP l:=(TilesChecked.cutoff (by omega) hpos_l).mp le_rfl
      exact (TilesChecked.cutoff (by decide:1120768 ≤ 1378559) hpos_l).mpr (by omega)
    exact he_min.trans hle
  have hu_le:u ≤ 1516000000000:=by
    by_contra! hgt
    have hpos_u:0 < u:=by omega
    have hj_le:1378559 ≤ YP 1516000000000 :=
      (TilesChecked.cutoff (by decide:1378559 ≤ 1378559) (by decide)).mp he_max
    have hlu:u ≤ 1516000000000 :=
      (TilesChecked.cutoff (by omega:j_u ≤ 1378559) (by decide)).mpr (by omega)
    omega
  have hl_le_u:l ≤ u:=hn_lo.trans hn_hi
  have hlog_l:=Tiles.edge_log_tight hpass_l hl_ge
  have hlog_u:=Tiles.edge_log_tight hpass_u (hl_ge.trans hl_le_u)
  have hjl_lt:Real.log (l:ℝ) < ((j_l:ℝ)+1)/R:=by
    have:(1:ℝ)/4294967296 < 1/(R:ℝ):=by norm_num [R]
    linarith only [hlog_l.2,this]
  have hju_lt:Real.log (u:ℝ) < ((j_u:ℝ)+1)/R:=by
    have:(1:ℝ)/4294967296 < 1/(R:ℝ):=by norm_num [R]
    linarith only [hlog_u.2,this]
  have hpow_l:l^19 ≤ B^29:=by
    have h1:l ≤ 1516000000000:=hl_le_u.trans hu_le
    exact (Nat.pow_le_pow_left h1 19).trans (by decide +kernel)
  have hpow_u:u^19 ≤ B^29:=(Nat.pow_le_pow_left hu_le 19).trans (by decide +kernel)
  have hlong_l:=SharpLong.total (B:=B) (x:=l) (a:=a) hq0 ha hc hden (by decide) (by omega)
    (Nat.cast_nonneg _) hep (Nat.cast_nonneg _) hD hpow_l
  have hlong_u:=SharpLong.total (B:=B) (x:=u) (a:=a) hq0 ha hc hden (by decide) (by omega)
    (Nat.cast_nonneg _) hep (Nat.cast_nonneg _) hD hpow_u
  have hl_ltB2:l < (B+1)*(B+1):=lt_of_le_of_lt (hl_le_u.trans hu_le) (by decide +kernel)
  have hl_lt37:l < 37^8:=lt_of_le_of_lt (hl_le_u.trans hu_le) (by decide +kernel)
  have hu_ltB2:u < (B+1)*(B+1):=lt_of_le_of_lt hu_le (by decide +kernel)
  have hu_lt37:u < 37^8:=lt_of_le_of_lt hu_le (by decide +kernel)
  have hmass_l:=WheelCert.full_mass_bounds B q a l (by decide) (by omega) hl_ltB2 hl_lt37
  have hmass_u:=WheelCert.full_mass_bounds B q a u (by decide) (by omega) hu_ltB2 hu_lt37
  have hamod:a % q = a:=Nat.mod_eq_of_lt ha
  have hmass_split (x:ℕ):WheelCert.mass B q a x =
      (∑ k ∈ (range (x+1)).filter (fun k =>k % q = a % q),WheelCert.short B k) +
      (∑ k ∈ (range (x+1)).filter (fun k =>k % q = a),WheelCert.long B k):=by
    unfold WheelCert.mass; rw [Finset.sum_add_distrib,hamod]
  have hsS_pos:(0:ℝ) < zQ q:=by exact_mod_cast hsS0
  have hφ_pos:(0:ℝ) < q.totient:=by exact_mod_cast hφ0
  have heff_pos:(0:ℝ) < Y7 q:=by
    have:0 < VW q*Y7 q:=hSG ▸ hsS0
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have FL:(0:ℝ) < R:=by norm_num [R]
  have hlogu_pos:0 < Real.log (u:ℝ):=Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  have hbud_real:(bud_l:ℝ) ≤ (420*(R:ℝ))*((l:ℝ)/(840*Real.log (u:ℝ))):=by
    have hlog_le3:(R:ℝ)*Real.log (u:ℝ) ≤ (j_u:ℝ)+1:=by
      have h1:(R:ℝ)*Real.log (u:ℝ) < (j_u:ℝ)+1:=by
        have:=mul_lt_mul_of_pos_left hju_lt FL
        rwa [mul_div_cancel₀ _ FL.ne'] at this
      linarith only [h1]
    have hbudR:(bud_l:ℝ)*(2*((j_u:ℝ)+1)) ≤ (R:ℝ)*(R:ℝ)*l:=by
      exact_mod_cast hbud
    have hden_pos:0 < 840*Real.log (u:ℝ):=by positivity
    rw [mul_div_assoc',le_div_iff₀ hden_pos]
    have hstep1:(bud_l:ℝ)*(840*Real.log (u:ℝ)) = 420/(R:ℝ)*((bud_l:ℝ)*(2*((R:ℝ)*Real.log (u:ℝ)))):=by
      field_simp [FL.ne']; ring
    have hstep2:(bud_l:ℝ)*(2*((R:ℝ)*Real.log (u:ℝ))) ≤ (bud_l:ℝ)*(2*((j_u:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog_le3]) (Nat.cast_nonneg _)
    have hstep3:(bud_l:ℝ)*(2*((R:ℝ)*Real.log (u:ℝ))) ≤ (R:ℝ)*(R:ℝ)*l :=
      hstep2.trans hbudR
    have hstep4:=mul_le_mul_of_nonneg_left hstep3 (by positivity:(0:ℝ) ≤ 420/(R:ℝ))
    have hstep5:420/(R:ℝ)*((R:ℝ)*(R:ℝ)*l) = (420*(R:ℝ))*l:=by
      field_simp [FL.ne']
    rw [hstep1,← hstep5]; exact hstep4
  have hrho_eq:(zQ q:ℝ)*(420*(R:ℝ))*((zO:ℝ)/((zh:ℝ)*Y7 q)) =
      (VW q:ℝ)*(420*(R:ℝ)*zO/zh):=by
    have zpG:(zQ q:ℝ) = (VW q:ℝ)*(Y7 q:ℝ):=by exact_mod_cast hSG
    rw [zpG]; field_simp [heff_pos.ne',show (zh:ℝ) ≠ 0 by norm_num [zh]]
  have hmain_eq (x:ℕ):(zQ q:ℝ)*(420*(R:ℝ))*((x:ℝ)/q.totient) =
      (Q3:ℝ)*(KK q:ℝ)*(x:ℝ):=by
    have zpH:(zQ q:ℝ) = (KK q:ℝ)*(q.totient:ℝ):=by exact_mod_cast hSX
    rw [zpH]; dsimp [Q3]; field_simp [hφ_pos.ne']; ring
  have hlogl_R:(R:ℝ)*Real.log (l:ℝ) ≤ (j_l:ℝ)+1:=by
    have:=mul_lt_mul_of_pos_left hjl_lt FL
    rw [mul_div_cancel₀ _ FL.ne'] at this; linarith only [this]
  have hlogu_R:(R:ℝ)*Real.log (u:ℝ) ≤ (j_u:ℝ)+1:=by
    have:=mul_lt_mul_of_pos_left hju_lt FL
    rw [mul_div_cancel₀ _ FL.ne'] at this; linarith only [this]
  have hnz_lR:((JI q B l).card:ℝ)*((j_l:ℝ)+1) = (nzJ_l:ℝ):=by exact_mod_cast hnz_l
  have hnz_uR:((JI q B u).card:ℝ)*((j_u:ℝ)+1) = (nzJ_u:ℝ):=by exact_mod_cast hnz_u
  have hchk_loR:(Q3:ℝ)*(KK q:ℝ)*(u:ℝ)+420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_l:ℝ) +
      420*(zQ q:ℝ)*(Ja q:ℝ)*((j_u:ℝ)+1) ≤
      (zQ q:ℝ)*((sLoNat:ℝ) - (Yc:ℝ)) +
      (VW q:ℝ)*((gLo_l:ℝ) - (VK q:ℝ))+(zQ q:ℝ)*(bud_l:ℝ):=by
    have h1:(Zm:ℝ)+(zQ q:ℝ)*(Yc:ℝ)+(VW q:ℝ)*(VK q:ℝ)+(Q3:ℝ)*(KK q:ℝ)*(u:ℝ) +
        420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_l:ℝ)+420*(zQ q:ℝ)*(Ja q:ℝ)*((j_u:ℝ)+1) ≤
        (Zm:ℝ)+(zQ q:ℝ)*(sLoNat:ℝ)+(VW q:ℝ)*(gLo_l:ℝ)+(zQ q:ℝ)*(bud_l:ℝ):=by exact_mod_cast hcheck_lo
    linarith only [h1]
  have hchk_hiR:(zQ q:ℝ)*((sHiNat:ℝ) - (Yc:ℝ)) +
      (VW q:ℝ)*((gHi_u:ℝ) - (VK q:ℝ))+420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_u:ℝ) +
      420*11*(zQ q:ℝ)*((j_u:ℝ)+1)+420*(zQ q:ℝ)*(Ja q:ℝ)*((j_u:ℝ)+1) ≤
      (Q3:ℝ)*(KK q:ℝ)*(l:ℝ)+(zQ q:ℝ)*(bud_l:ℝ):=by
    have h1:(Zm:ℝ)+(zQ q:ℝ)*(sHiNat:ℝ)+(VW q:ℝ)*(gHi_u:ℝ)+420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_u:ℝ) +
        420*11*(zQ q:ℝ)*((j_u:ℝ)+1)+420*(zQ q:ℝ)*(Ja q:ℝ)*((j_u:ℝ)+1) ≤
        (Zm:ℝ)+(zQ q:ℝ)*(Yc:ℝ)+(VW q:ℝ)*(VK q:ℝ)+(Q3:ℝ)*(KK q:ℝ)*(l:ℝ) +
        (zQ q:ℝ)*(bud_l:ℝ):=by exact_mod_cast hcheck_hi
    linarith only [h1]
  have hfac_pos:(0:ℝ) < (zQ q:ℝ)*(420*(R:ℝ)):=by positivity
  have zdE:(u:ℝ)/q.totient - (l:ℝ)/(840*Real.log (u:ℝ))+(Ja q:ℝ)*Real.log (u:ℝ) ≤ psi q a l:=by
    apply le_of_mul_le_mul_left _ hfac_pos
    have h1:(zQ q:ℝ)*(420*(R:ℝ))*psi q a l ≥
        (zQ q:ℝ)*((420*(R:ℝ)) * ∑ k ∈ (range (l+1)).filter (fun k =>k % q = a % q),WheelCert.short B k) +
        (zQ q:ℝ)*(420*(R:ℝ))*(∑ k ∈ (range (l+1)).filter (fun k =>k % q = a),WheelCert.long B k):=by
      have hm:=hmass_l.1
      rw [hmass_split l] at hm
      have hmul:=mul_le_mul_of_nonneg_left hm hfac_pos.le
      change _ ≤ (zQ q:ℝ)*(420*(R:ℝ))*psi q a l at hmul
      linarith only [hmul]
    have hsh:=mul_le_mul_of_nonneg_left hsLo hsS_pos.le
    have hlg:=mul_le_mul_of_nonneg_left (abs_le.mp hlong_l).1 hfac_pos.le
    have hcg:=mul_le_mul_of_nonneg_left hgLo (Nat.cast_nonneg (VW q))
    have hnz_b:(zQ q:ℝ)*(420*(R:ℝ))*(((JI q B l).card:ℝ)*((Y6 q:ℝ)*Real.log (l:ℝ))) ≤
        420*zQ q*Y6 q*nzJ_l:=by
      have hmul:=mul_le_mul_of_nonneg_left hlogl_R (show (0:ℝ) ≤ 420*zQ q*Y6 q*(JI q B l).card by positivity)
      rw [← hnz_lR]; linarith only [hmul]
    have htw_b:(zQ q:ℝ)*(420*(R:ℝ))*((Ja q:ℝ)*Real.log (u:ℝ)) ≤
        420*zQ q*Ja q*((j_u:ℝ)+1):=by
      have hmul:=mul_le_mul_of_nonneg_left hlogu_R (show (0:ℝ) ≤ 420*zQ q*Ja q by positivity)
      linarith only [hmul]
    have hbd_b:=mul_le_mul_of_nonneg_left hbud_real hsS_pos.le
    have hmain:=hmain_eq u
    have hlg_rew:(zQ q:ℝ)*(420*(R:ℝ)) *
        (((zO:ℝ)/((zh:ℝ)*Y7 q)) * ∑ d ∈ Vu q B l,(μ d:ℝ)*Y1 B l d) =
        (VW q:ℝ)*((420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B l,(μ d:ℝ)*Y1 B l d):=by
      rw [← mul_assoc,hrho_eq]; ring
    simp only [mul_add,mul_sub] at hlg ⊢
    rw [hlg_rew] at hlg
    rw [hmain]
    have zbS:(R:ℝ) = 49152:=by norm_num [R]
    rw [zbS] at h1 hsh hlg hcg hnz_b htw_b hbd_b ⊢
    rw [mul_neg] at hlg
    rw [← mul_assoc (zQ q:ℝ) (420*(49152:ℝ))] at hbd_b
    have hlong_lo:(VW q:ℝ)*((gLo_l:ℝ) - (VK q:ℝ)) - 420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_l:ℝ) ≤
        (zQ q:ℝ)*(420*49152) * ∑ k ∈ (range (l+1)).filter (fun k =>k % q = a),WheelCert.long B k:=by
      linarith only [hlg,hcg,hnz_b]
    have hpsi_lo:(zQ q:ℝ)*((sLoNat:ℝ) - (Yc:ℝ))+(VW q:ℝ)*((gLo_l:ℝ) - (VK q:ℝ)) -
        420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_l:ℝ) ≤
        (zQ q:ℝ)*(420*49152)*psi q a l:=by
      linarith only [h1,hsh,hlong_lo]
    calc (Q3:ℝ)*(KK q:ℝ)*(u:ℝ) -
          (zQ q:ℝ)*(420*49152)*((l:ℝ)/(840*Real.log (u:ℝ))) +
          (zQ q:ℝ)*(420*49152)*((Ja q:ℝ)*Real.log (u:ℝ))
        ≤ (Q3:ℝ)*(KK q:ℝ)*(u:ℝ) - (zQ q:ℝ)*(bud_l:ℝ) +
          420*(zQ q:ℝ)*(Ja q:ℝ)*((j_u:ℝ)+1):=by linarith only [hbd_b,htw_b]
      _ ≤ (zQ q:ℝ)*((sLoNat:ℝ) - (Yc:ℝ))+(VW q:ℝ)*((gLo_l:ℝ) - (VK q:ℝ)) -
          420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_l:ℝ):=by linarith only [hchk_loR]
      _ ≤ (zQ q:ℝ)*(420*49152)*psi q a l:=hpsi_lo
  have zdF:psi q a u ≤ (l:ℝ)/q.totient+(l:ℝ)/(840*Real.log (u:ℝ)) - (Ja q:ℝ)*Real.log (u:ℝ):=by
    apply le_of_mul_le_mul_left _ hfac_pos
    have h1:(zQ q:ℝ)*(420*(R:ℝ))*psi q a u ≤
        (zQ q:ℝ)*((420*(R:ℝ)) * ∑ k ∈ (range (u+1)).filter (fun k =>k % q = a % q),WheelCert.short B k) +
        (zQ q:ℝ)*(420*(R:ℝ))*(∑ k ∈ (range (u+1)).filter (fun k =>k % q = a),WheelCert.long B k) +
        (zQ q:ℝ)*(420*(R:ℝ))*(11*Real.log (u:ℝ)):=by
      have hm:=hmass_u.2
      rw [hmass_split u] at hm
      have hmul:=mul_le_mul_of_nonneg_left hm hfac_pos.le
      change (zQ q:ℝ)*(420*(R:ℝ))*psi q a u ≤ _ at hmul
      linarith only [hmul]
    have hsh:=mul_le_mul_of_nonneg_left hsHi hsS_pos.le
    have hlg:=mul_le_mul_of_nonneg_left (abs_le.mp hlong_u).2 hfac_pos.le
    have hcg:=mul_le_mul_of_nonneg_left hgHi (Nat.cast_nonneg (VW q))
    have hnz_b:(zQ q:ℝ)*(420*(R:ℝ))*(((JI q B u).card:ℝ)*((Y6 q:ℝ)*Real.log (u:ℝ))) ≤
        420*zQ q*Y6 q*nzJ_u:=by
      have hmul:=mul_le_mul_of_nonneg_left hlogu_R (show (0:ℝ) ≤ 420*zQ q*Y6 q*(JI q B u).card by positivity)
      rw [← hnz_uR]; linarith only [hmul]
    have h11_b:(zQ q:ℝ)*(420*(R:ℝ))*(11*Real.log (u:ℝ)) ≤
        420*11*zQ q*((j_u:ℝ)+1):=by
      have hmul:=mul_le_mul_of_nonneg_left hlogu_R (show (0:ℝ) ≤ 420*11*zQ q by positivity)
      linarith only [hmul]
    have htw_b:(zQ q:ℝ)*(420*(R:ℝ))*((Ja q:ℝ)*Real.log (u:ℝ)) ≤
        420*zQ q*Ja q*((j_u:ℝ)+1):=by
      have hmul:=mul_le_mul_of_nonneg_left hlogu_R (show (0:ℝ) ≤ 420*zQ q*Ja q by positivity)
      linarith only [hmul]
    have hbd_b:=mul_le_mul_of_nonneg_left hbud_real hsS_pos.le
    have hmain:=hmain_eq l
    have hlg_rew:(zQ q:ℝ)*(420*(R:ℝ)) *
        (((zO:ℝ)/((zh:ℝ)*Y7 q)) * ∑ d ∈ Vu q B u,(μ d:ℝ)*Y1 B u d) =
        (VW q:ℝ)*((420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B u,(μ d:ℝ)*Y1 B u d):=by
      rw [← mul_assoc,hrho_eq]; ring
    simp only [mul_add,mul_sub] at hlg ⊢
    rw [hlg_rew] at hlg
    rw [hmain]
    have zbS:(R:ℝ) = 49152:=by norm_num [R]
    rw [zbS] at h1 hsh hlg hcg hnz_b h11_b htw_b hbd_b ⊢
    rw [← mul_assoc (zQ q:ℝ) (420*(49152:ℝ))] at hbd_b
    have hlong_hi:(zQ q:ℝ)*(420*49152) * ∑ k ∈ (range (u+1)).filter (fun k =>k % q = a),WheelCert.long B k ≤
        (VW q:ℝ)*((gHi_u:ℝ) - (VK q:ℝ))+420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_u:ℝ):=by
      linarith only [hlg,hcg,hnz_b]
    have hpsi_hi:(zQ q:ℝ)*(420*49152)*psi q a u ≤
        (zQ q:ℝ)*((sHiNat:ℝ) - (Yc:ℝ))+(VW q:ℝ)*((gHi_u:ℝ) - (VK q:ℝ)) +
        420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_u:ℝ)+420*11*(zQ q:ℝ)*((j_u:ℝ)+1):=by
      linarith only [h1,hsh,hlong_hi,h11_b]
    calc (zQ q:ℝ)*(420*49152)*psi q a u
        ≤ (zQ q:ℝ)*((sHiNat:ℝ) - (Yc:ℝ))+(VW q:ℝ)*((gHi_u:ℝ) - (VK q:ℝ)) +
          420*(zQ q:ℝ)*(Y6 q:ℝ)*(nzJ_u:ℝ)+420*11*(zQ q:ℝ)*((j_u:ℝ)+1):=hpsi_hi
      _ ≤ (Q3:ℝ)*(KK q:ℝ)*(l:ℝ)+(zQ q:ℝ)*(bud_l:ℝ) -
          420*(zQ q:ℝ)*(Ja q:ℝ)*((j_u:ℝ)+1):=by linarith only [hchk_hiR]
      _ ≤ (Q3:ℝ)*(KK q:ℝ)*(l:ℝ) +
          (zQ q:ℝ)*(420*49152)*((l:ℝ)/(840*Real.log (u:ℝ))) -
          (zQ q:ℝ)*(420*49152)*((Ja q:ℝ)*Real.log (u:ℝ)):=by linarith only [hbd_b,htw_b]
  by_cases htw:Qp q = true
  · rw [if_pos htw]
    have htw1:(Ja q:ℝ) = 1:=by simp [Ja,htw]
    rw [htw1,one_mul] at zdE zdF
    exact Grid.interpolate_twice q a l n u (by omega) hn_lo hn_hi zdE zdF
  · rw [if_neg htw]
    have htw0:(Ja q:ℝ) = 0:=by simp [Ja,htw]
    rw [htw0,zero_mul,add_zero] at zdE
    rw [htw0,zero_mul,sub_zero] at zdF
    exact Grid.interpolate q a l n u (by omega) hn_lo hn_hi zdE zdF
end Center
end

end B6f45

end
