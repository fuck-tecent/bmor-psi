import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.CarriedBSJoin

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace BitCore
open Finset Words ShiftPack
noncomputable def zd {α:Type} (xs:List ℕ) (f:List ℕ → α):α :=
  match xs with
  | [] =>f []
  | a :: t =>zb a fun a =>zd t fun t =>f (a :: t)
noncomputable def zbk {α:Type} (xs:List ℕ) (f:List ℕ → α):zd xs f = f xs:=by
  induction xs generalizing f with
  | nil =>rfl
  | cons a t ih =>simp only [zd,bindN_eq,ih]
noncomputable def Yq {α:Type} (p:ℕ × ℕ) (f:ℕ → ℕ → α):α :=
  match p with | (a,b) =>zb a fun a =>zb b fun b =>f a b
noncomputable def Kg {α:Type} (p:ℕ × ℕ) (f:ℕ → ℕ → α):Yq p f = f p.1 p.2:=by
  rcases p with ⟨a,b⟩; simp only [Yq,bindN_eq]
noncomputable def zep {α:Type} (p:ℕ × ℕ × ℕ) (f:ℕ → ℕ → ℕ → α):α :=
  match p with | (a,b,c) =>zb a fun a =>zb b fun b =>zb c fun c =>f a b c
noncomputable def zgs {α:Type} (p:ℕ × ℕ × ℕ) (f:ℕ → ℕ → ℕ → α):zep p f = f p.1 p.2.1 p.2.2:=by
  rcases p with ⟨a,b,c⟩; simp only [zep,bindN_eq]
noncomputable def zF {α:Type} (xs:List (ℕ × ℕ × ℕ)) (f:List (ℕ × ℕ × ℕ) → α):α :=
  match xs with
  | [] =>f []
  | (a,b,c) :: t =>zb a fun a =>zb b fun b =>zb c fun c =>zF t fun t =>f ((a,b,c) :: t)
noncomputable def E1 {α:Type} (xs:List (ℕ × ℕ × ℕ)) (f:List (ℕ × ℕ × ℕ) → α) :
    zF xs f = f xs:=by
  induction xs generalizing f with
  | nil =>rfl
  | cons p t ih =>rcases p with ⟨a,b,c⟩; simp only [zF,bindN_eq,ih]
noncomputable def Io {α:Type} (p:ℕ × ℕ × ℕ × ℕ) (f:ℕ → ℕ → ℕ → ℕ → α):α :=
  match p with
  | (a,b,c,d) =>zb a fun a =>zb b fun b =>zb c fun c =>zb d fun d =>f a b c d
noncomputable def zeq {α:Type} (p:ℕ × ℕ × ℕ × ℕ) (f:ℕ → ℕ → ℕ → ℕ → α) :
    Io p f = f p.1 p.2.1 p.2.2.1 p.2.2.2:=by
  rcases p with ⟨a,b,c,d⟩; simp only [Io,bindN_eq]
noncomputable def zdU {a b:ℕ}:Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true,fun h =>h ▸ Nat.beq_refl a⟩
noncomputable def coprime_mod_left_iff (a q:ℕ):(a % q).Coprime q ↔ a.Coprime q:=by
  simp only [Nat.Coprime]
  rw [← Nat.gcd_rec,Nat.gcd_comm]
noncomputable def zei {w La Lb L:ℕ} (f g:ℕ → ℕ)
    (hconv:∀ k < L,
      (∑ i ∈ range (k+1),(if i < La then f i else 0)*(if k - i < Lb then g (k - i) else 0)) < 2^w) :
    Nat.land (Nat.mul (word (2^w) La f) (word (2^w) Lb g)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w L)) 1) =
      word (2^w) L (fun k =>
        ∑ i ∈ range (k+1),(if i < La then f i else 0)*(if k - i < Lb then g (k - i) else 0)):=by
  rw [Qy,Zh,ZN,ZP,Zh,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  let f':=fun i =>if i < La then f i else 0
  let g':=fun j =>if j < Lb then g j else 0
  let c:=fun k =>∑ i ∈ range (k+1),f' i*g' (k - i)
  have hmul:word (2^w) La f*word (2^w) Lb g =
      ∑ p ∈ range La ×ˢ range Lb,f p.1*g p.2*(2^w)^(p.1+p.2):=by
    unfold word
    rw [Finset.sum_mul_sum,Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ =>Finset.sum_congr rfl fun j _ =>?_
    rw [pow_add]; ring
  rw [hmul,← Finset.sum_filter_add_sum_filter_not (range La ×ˢ range Lb) (fun p =>p.1+p.2 < L)]
  have hhi_dvd:(2^w)^L ∣
      ∑ p ∈ (range La ×ˢ range Lb).filter (fun p =>¬ p.1+p.2 < L),f p.1*g p.2*(2^w)^(p.1+p.2):=by
    apply Finset.dvd_sum; intro p hp
    have hge:L ≤ p.1+p.2:=by have:=(Finset.mem_filter.mp hp).2; omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2^w) hge) _
  obtain ⟨Q,hQ⟩:=hhi_dvd
  have hlo_eq:∑ p ∈ (range La ×ˢ range Lb).filter (fun p =>p.1+p.2 < L),f p.1*g p.2*(2^w)^(p.1+p.2) =
      word (2^w) L c:=by
    have hpart:∑ p ∈ (range La ×ˢ range Lb).filter (fun p =>p.1+p.2 < L),f p.1*g p.2*(2^w)^(p.1+p.2) =
        ∑ k ∈ range L,∑ p ∈ ((range La ×ˢ range Lb).filter (fun p =>p.1+p.2 < L)).filter (fun p =>p.1+p.2 = k),
          f p.1*g p.2*(2^w)^(p.1+p.2):=by
      rw [← Finset.sum_fiberwise_of_maps_to (g:=fun p:ℕ × ℕ =>p.1+p.2) (t:=range L)]
      intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    rw [hpart]; unfold word
    refine Finset.sum_congr rfl fun k hk =>?_
    have hklt:=Finset.mem_range.mp hk
    rw [show c k*(2^w)^k = ∑ i ∈ range (k+1),f' i*g' (k - i)*(2^w)^k by
      dsimp [c]; rw [Finset.sum_mul]]
    symm
    refine Finset.sum_bij_ne_zero (fun i _ _ =>(i,k - i)) ?_ ?_ ?_ ?_
    · intro i hi hne
      have hilt:i < k+1:=Finset.mem_range.mp hi
      have hia:i < La:=by by_contra h; simp [f',h] at hne
      have hjb:k - i < Lb:=by by_contra h; simp [g',h] at hne
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact ⟨⟨⟨hia,hjb⟩,by omega⟩,by omega⟩
    · intro i1 _ _ i2 _ _ heq; exact (Prod.mk.inj heq).1
    · intro p hp hne
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp
      refine ⟨p.1,Finset.mem_range.mpr (by omega),?_,?_⟩
      · simp only [f',g',if_pos hp.1.1.1,show k - p.1 = p.2 by omega,if_pos hp.1.1.2]
        rw [← hp.2]; exact hne
      · ext <;> simp; omega
    · intro i hi hne
      have hilt:i < k+1:=Finset.mem_range.mp hi
      have hia:i < La:=by by_contra h; simp [f',h] at hne
      have hjb:k - i < Lb:=by by_contra h; simp [g',h] at hne
      simp only [f',g',if_pos hia,if_pos hjb,show i+(k - i) = k by omega]
  rw [hlo_eq,hQ,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (QD (2^w) L c (Nat.two_pow_pos w) hconv)]
noncomputable def zxa {α:Type} {w La Lb L:ℕ} (S:Finset α) (u v:α → ℕ → ℕ)
    (hconv:∀ k < L,
      (∑ t ∈ S,∑ i ∈ range (k+1),(if i < La then u t i else 0)*(if k - i < Lb then v t (k - i) else 0)) < 2^w) :
    (∑ t ∈ S,word (2^w) La (u t)*word (2^w) Lb (v t)) % (2^w)^L =
      word (2^w) L (fun k =>
        ∑ t ∈ S,∑ i ∈ range (k+1),(if i < La then u t i else 0)*(if k - i < Lb then v t (k - i) else 0)):=by
  have hterm:∀ t ∈ S,
      (word (2^w) La (u t)*word (2^w) Lb (v t)) % (2^w)^L =
        word (2^w) L (fun k =>
          ∑ i ∈ range (k+1),(if i < La then u t i else 0)*(if k - i < Lb then v t (k - i) else 0)):=by
    intro t ht
    have h1:=zei (w:=w) (La:=La) (Lb:=Lb) (L:=L) (u t) (v t) (fun k hk =>by
      have hle:(∑ i ∈ range (k+1),(if i < La then u t i else 0)*(if k - i < Lb then v t (k - i) else 0)) ≤
          ∑ s ∈ S,∑ i ∈ range (k+1),(if i < La then u s i else 0)*(if k - i < Lb then v s (k - i) else 0) :=
        Finset.single_le_sum (f:=fun s =>∑ i ∈ range (k+1),(if i < La then u s i else 0)*(if k - i < Lb then v s (k - i) else 0)) (fun _ _ =>Nat.zero_le _) ht
      exact lt_of_le_of_lt hle (hconv k hk))
    rw [Qy,Zh,ZN,ZP,Zh,Nat.one_shiftLeft,
      Nat.and_two_pow_sub_one_eq_mod,pow_mul] at h1
    exact h1
  have hsum_mod:(∑ t ∈ S,word (2^w) La (u t)*word (2^w) Lb (v t)) % (2^w)^L =
      (∑ t ∈ S,(word (2^w) La (u t)*word (2^w) Lb (v t)) % (2^w)^L) % (2^w)^L:=by
    rw [Finset.sum_nat_mod]
  rw [hsum_mod,Finset.sum_congr rfl hterm]
  have hword_sum:(∑ t ∈ S,word (2^w) L (fun k =>
        ∑ i ∈ range (k+1),(if i < La then u t i else 0)*(if k - i < Lb then v t (k - i) else 0))) =
      word (2^w) L (fun k =>
        ∑ t ∈ S,∑ i ∈ range (k+1),(if i < La then u t i else 0)*(if k - i < Lb then v t (k - i) else 0)):=by
    unfold word
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ =>?_
    rw [Finset.sum_mul]
  rw [hword_sum,Nat.mod_eq_of_lt (QD (2^w) L _ (Nat.two_pow_pos w) hconv)]
noncomputable def zrC (b:ℕ) (hb:1 ≤ b):∀ i:ℕ,
    b^i ≡ 1+i*(b - 1) [MOD (b - 1)*(b - 1)]:=by
  intro i
  induction i with
  | zero =>simp; rfl
  | succ i ih =>
    have hbe:b = 1+(b - 1):=by omega
    have hmul:=ih.mul_right b
    have U9:(1+i*(b - 1))*b = (1+(i+1)*(b - 1))+i*((b - 1)*(b - 1)):=by
      have h:(1+i*(b - 1))*(1+(b - 1)) = (1+(i+1)*(b - 1))+i*((b - 1)*(b - 1)):=by ring
      rwa [← hbe] at h
    rw [pow_succ]
    refine hmul.trans ?_
    rw [U9]
    change (_+_*_) % _ = _
    rw [Nat.add_mul_mod_self_right]
noncomputable def zaT {w L:ℕ} (hw:0 < w) (f:ℕ → ℕ)
    (h0:∑ i ∈ range L,f i < 2^w - 1)
    (h1:∑ i ∈ range L,i*f i < 2^w - 1) :
    let m:=2^w - 1
    let rem:=word (2^w) L f % (m*m)
    rem % m = ∑ i ∈ range L,f i ∧ rem/m = ∑ i ∈ range L,i*f i:=by
  intro m rem
  have hb:1 ≤ 2^w:=Nat.one_le_two_pow
  have hm_pos:0 < m:=by have:=Nat.one_lt_two_pow hw.ne'; omega
  have hcong_all:∀ n,word (2^w) n f ≡ (∑ i ∈ range n,f i)+(∑ i ∈ range n,i*f i)*m [MOD m*m]:=by
    intro n
    induction n with
    | zero =>simp [word]; rfl
    | succ n ih =>
      unfold word at ih ⊢
      rw [sum_range_succ,sum_range_succ,sum_range_succ]
      have hterm:=(zrC (2^w) hb n).mul_left (f n)
      have hcomb:=ih.add hterm
      convert hcomb using 1
      ring
  have hcong:=hcong_all L
  have hlt:(∑ i ∈ range L,f i)+(∑ i ∈ range L,i*f i)*m < m*m:=by
    have hle:(∑ i ∈ range L,i*f i+1)*m ≤ m*m:=Nat.mul_le_mul_right m h1
    rw [Nat.add_mul,Nat.one_mul] at hle
    omega
  have hrem_eq:rem = (∑ i ∈ range L,f i)+(∑ i ∈ range L,i*f i)*m:=by
    change word (2^w) L f % (m*m) = _
    rw [hcong,Nat.mod_eq_of_lt hlt]
  rw [hrem_eq]
  refine ⟨?_,?_⟩
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h0]
  · rw [Nat.add_mul_div_right _ _ hm_pos,Nat.div_eq_of_lt h0,Nat.zero_add]
noncomputable def word_pair_group (b m:ℕ) (f:ℕ → ℕ) :
    word b (m*2) f = word (b*b) m (fun j =>f (2*j)+f (2*j+1)*b):=by
  induction m with
  | zero =>simp [word]
  | succ m ih =>
    rw [show (m+1)*2 = m*2+2 by ring,Words.split b (m*2) 2,ih]
    unfold word
    rw [sum_range_succ,sum_range_succ,sum_range_zero,sum_range_succ]
    simp only [Nat.zero_add,Nat.add_zero,pow_zero,Nat.mul_one,pow_one,mul_pow,← pow_add,
      show m*2 = 2*m by ring,show m+m = 2*m by ring]
    ring
noncomputable def zgc (b R m:ℕ) (f:ℕ → ℕ) :
    word b (m*R) f = word (b^R) m (fun j =>word b R (fun r =>f (j*R+r))):=by
  induction m with
  | zero =>simp [word]
  | succ m ih =>
    rw [show (m+1)*R = m*R+R by ring,Words.split b (m*R) R,ih]
    unfold word
    rw [sum_range_succ,← pow_mul,show R*m = m*R by ring,Nat.mul_comm (b^(m*R))]
noncomputable def Q8:ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ =>[]
  | d+1,w,h =>Yj d (Nat.mul 2 h) w :: Q8 d (Nat.mul 2 w) (Nat.mul 2 h)
noncomputable def VI:ℕ → ℕ → List ℕ → ℕ → ℕ
  | _,_,[],x =>x
  | w,h,m :: ms,x =>
    zb x fun x =>
    zb (VI (Nat.mul 2 w) (Nat.mul 2 h) ms x) fun r =>
    zb (Nat.land r m) fun lo =>
    Nat.add lo (Nat.shiftLeft (Nat.sub r lo) (Nat.sub h w))
noncomputable def zeF (d w h:ℕ) (hw:0 < w) (hle:w ≤ h) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    VI w h (Q8 d w h) (word (2^w) (2^d) f) = word (2^h) (2^d) f:=by
  induction d generalizing w h f with
  | zero =>simp [Q8,VI,word]
  | succ d ih =>
    have hgroup:word (2^w) (2^(d+1)) f =
        word (2^(2*w)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w):=by
      rw [pow_succ,word_pair_group,← pow_add,show w+w = 2*w by omega]
    have hfit2:∀ i < 2^d,f (2*i)+f (2*i+1)*2^w < 2^(2*w):=fun i hi =>by
      have h0:=hf (2*i) (by rw [pow_succ']; omega)
      have h1:=hf (2*i+1) (by rw [pow_succ']; omega)
      have hp:2^(2*w) = 2^w*2^w:=by rw [two_mul,pow_add]
      rw [hp]; nlinarith
    simp only [Q8,VI,bindN_eq]
    rw [hgroup]
    simp only [Zh]
    rw [ih (2*w) (2*h) (by omega) (by omega) _ hfit2]
    have h2h:0 < 2*h:=by omega
    have hfg:∀ i < 2^d,f (2*i)+f (2*i+1)*2^w < 2^(2*h):=fun i hi =>
      (hfit2 i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlo:Nat.land (word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w))
        (Yj d (2*h) w) = word (2^(2*h)) (2^d) (fun i =>f (2*i)):=by
      rw [Qy,Kz]
      have h:=VT (w:=2*h) (n:=2^d) (s:=0) (k:=w) h2h (by omega) _ hfg
      simp only [Nat.shiftRight_zero] at h
      refine h.trans (zT fun i hi =>?_)
      have h0:=hf (2*i) (by rw [pow_succ']; omega)
      rw [Nat.mul_comm (f (2*i+1)),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    rw [hlo,Zg,ZP,ZN,ZN,
      J4 _ _ _ _ (fun i _ =>Nat.le_add_right _ _)]
    have Qm:word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w - f (2*i)) =
        word (2^(2*h)) (2^d) (fun i =>f (2*i+1)*2^w) :=
      zT fun i _ =>Nat.add_sub_cancel_left _ _
    rw [Qm,Nat.shiftLeft_eq,ZQ,Z2]
    have hpow_hw:2^w*2^(h - w) = 2^h:=by rw [← pow_add,show w+(h - w) = h by omega]
    have zbX:word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^w*2^(h - w)) =
        word (2^(2*h)) (2^d) (fun i =>f (2*i)+f (2*i+1)*2^h) :=
      zT fun i _ =>by rw [Nat.mul_assoc,hpow_hw]
    rw [zbX,pow_succ,word_pair_group,← pow_add,show h+h = 2*h by omega]
noncomputable def Vn:ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ =>[]
  | d+1,w,h =>Yj d (Nat.mul 2 w) h :: Vn d (Nat.mul 2 w) (Nat.mul 2 h)
noncomputable def za5:ℕ → ℕ → List ℕ → ℕ → ℕ
  | _,_,[],x =>x
  | w,h,m :: ms,x =>
    zb x fun x =>
    zb (Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x w) m) h)) fun r =>
    za5 (Nat.mul 2 w) (Nat.mul 2 h) ms r
noncomputable def zfZ (d w h x:ℕ) :
    za5 w h (Vn d w h) x = VS d w h x:=by
  induction d generalizing w h x with
  | zero =>rfl
  | succ d ih =>
    simp only [Vn,za5,VS,bindN_eq]
    exact ih (Nat.mul 2 w) (Nat.mul 2 h) _
noncomputable def Uj (d w b:ℕ):ℕ :=
  zb (Nat.shiftLeft w b) fun H =>
  Nat.shiftLeft (Yj (Nat.sub (Nat.sub d 1) b) (Nat.mul 2 H) H) H
noncomputable def zqB {d w b:ℕ} (hw:0 < w) (hb:b < d) :
    Uj d w b = word (2^w) (2^d) (fun i =>if i.testBit b then 2^w - 1 else 0):=by
  unfold Uj
  simp only [bindN_eq,ZP,Zh,ZN,Nat.shiftLeft_eq]
  rw [Kz]
  set H:=w*2^b
  have hpowH:2^H - 1 = word (2^w) (2^b) (fun _ =>2^w - 1):=by
    have h1:=zcs w (2^b) hw
    rw [ZQ,← pow_mul] at h1
    rw [← h1]
    exact zT fun _ _ =>Nat.one_mul _
  have zb1:word (2^(2*H)) (2^(d - 1 - b)) (fun _ =>2^H - 1)*2^H =
      word (2^H) (2*2^(d - 1 - b)) (fun k =>if k % 2 = 1 then 2^H - 1 else 0):=by
    rw [show 2*2^(d - 1 - b) = 2^(d - 1 - b)*2 by ring,
      word_pair_group,ZQ,show 2^H*2^H = 2^(2*H) by rw [← pow_add,Nat.two_mul]]
    refine zT fun j _ =>?_
    have hev:(2*j) % 2 = 0:=by omega
    have hod:(2*j+1) % 2 = 1:=by omega
    simp only [hev,hod,Nat.zero_ne_one,↓reduceIte,Nat.zero_add]
  have h2pow:2*2^(d - 1 - b) = 2^(d - b):=by
    rw [← pow_succ',show d - 1 - b+1 = d - b by omega]
  rw [zb1,h2pow]
  have hblock_exp:∀ m:ℕ,
      word (2^(w*2^b)) m (fun k =>if k % 2 = 1 then 2^(w*2^b) - 1 else 0) =
      word (2^w) (m*2^b) (fun i =>if i.testBit b then 2^w - 1 else 0):=by
    intro m
    induction m with
    | zero =>simp [word]
    | succ m ih =>
      rw [show (m+1)*2^b = m*2^b+2^b by ring,Words.split (2^w) (m*2^b) (2^b)]
      unfold word at ih ⊢
      rw [sum_range_succ,ih]
      refine congrArg (_ + ·) ?_
      have hpm:(2^w)^(m*2^b) = (2^(w*2^b))^m:=by
        rw [← pow_mul,← pow_mul,show w*(m*2^b) = w*2^b*m by ring]
      rw [hpm,Nat.mul_comm ((2^(w*2^b))^m)]
      refine congrArg (· * ((2^(w*2^b))^m)) ?_
      dsimp only
      split_ifs with hm
      · rw [hpowH]
        refine zT fun r hr =>?_
        have htb:(m*2^b+r).testBit b = true:=by
          rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod,
            Nat.mul_comm m (2^b),Nat.mul_add_div (Nat.two_pow_pos b),Nat.div_eq_of_lt hr,Nat.add_zero,hm]
          rfl
        rw [if_pos htb]
      · symm; apply Finset.sum_eq_zero; intro r hr
        have hrlt:=Finset.mem_range.mp hr
        have htb:(m*2^b+r).testBit b = false:=by
          rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod,
            Nat.mul_comm m (2^b),Nat.mul_add_div (Nat.two_pow_pos b),Nat.div_eq_of_lt hrlt,Nat.add_zero]
          have:m % 2 = 0:=by omega
          rw [this]; rfl
        rw [htb]; simp
  rw [hblock_exp (2^(d - b)),← pow_add,show d - b+b = d by omega]
noncomputable def zw8 {w n:ℕ} (hw:0 < w) (f:ℕ → ℕ) (p:ℕ → Bool)
    (hf:∀ i < n,f i < 2^w) :
    word (2^w) n f &&& word (2^w) n (fun i =>if p i then 2^w - 1 else 0) =
      word (2^w) n (fun i =>if p i then f i else 0):=by
  have hfit1:∀ i < n,(if p i then 2^w - 1 else 0) < 2^w:=fun i _ =>by
    split_ifs; exact Nat.sub_lt (Nat.two_pow_pos w) (by decide); exact Nat.two_pow_pos w
  have hfit2:∀ i < n,(if p i then f i else 0) < 2^w:=fun i hi =>by
    split_ifs; exact hf i hi; exact Nat.two_pow_pos w
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and,QI hw _ hf,QI hw _ hfit1,QI hw _ hfit2]
  by_cases hlt:j/w < n
  · rw [decide_eq_true hlt,Bool.true_and,Bool.true_and,Bool.true_and]
    cases hp:p (j/w)
    · simp
    · simp only [↓reduceIte,Nat.testBit_two_pow_sub_one,decide_eq_true (Nat.mod_lt j hw),Bool.and_true]
  · simp [hlt]
noncomputable def zck (d w:ℕ):ℕ → List ℕ
  | 0 =>[]
  | k+1 =>
    let b0:=Nat.mul 4 k
    [Uj d w b0,
     Nat.shiftLeft (Uj d w (Nat.add b0 1)) 1,
     Nat.shiftLeft (Uj d w (Nat.add b0 2)) 2,
     Nat.shiftLeft (Uj d w (Nat.add b0 3)) 3] ++ zck d w k
noncomputable def JG (d w:ℕ):List ℕ :=
  let rem:=Nat.mod d 4
  let top:=(List.range rem).reverse.map (fun b =>Uj d w (Nat.add (Nat.sub d rem) b))
  top ++ zck d w (Nat.div d 4)
noncomputable def zcm (x0 x1 x2 x3:ℕ):List ℕ → ℕ → ℕ
  | m0 :: m1 :: m2 :: m3 :: rest,acc =>
    zb (Nat.add (Nat.add (Nat.land x0 m0) (Nat.land x1 m1))
                   (Nat.add (Nat.land x2 m2) (Nat.land x3 m3))) fun nib =>
    zb (if Nat.beq acc 0 then nib else Nat.add (Nat.shiftLeft acc 4) nib) fun acc' =>
    zcm x0 x1 x2 x3 rest acc'
  | _,acc =>acc
noncomputable def zqL (a m k:ℕ):(a <<< k) &&& (m <<< k) = (a &&& m) <<< k:=by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft]
  by_cases h:k ≤ j <;> simp [h]
noncomputable def zcK {d w b k:ℕ} (hw:0 < w) (hb:b < d) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    Nat.land (Nat.shiftLeft (word (2^w) (2^d) f) k) (Nat.shiftLeft (Uj d w b) k) =
      word (2^w) (2^d) (fun i =>(if i.testBit b then 2^k else 0)*f i):=by
  rw [Qy,ZP,ZP,zqL,zqB hw hb,
      zw8 hw f (fun i =>i.testBit b) hf,Nat.shiftLeft_eq,ZQ]
  exact zT fun i _ =>by split_ifs <;> ring
noncomputable def zrg {d w:ℕ} (hw:0 < w) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    ∀ k:ℕ,4*k ≤ d → ∀ acc:ℕ → ℕ,
      zcm (word (2^w) (2^d) f)
        (Nat.shiftLeft (word (2^w) (2^d) f) 1)
        (Nat.shiftLeft (word (2^w) (2^d) f) 2)
        (Nat.shiftLeft (word (2^w) (2^d) f) 3)
        (zck d w k) (word (2^w) (2^d) acc) =
      word (2^w) (2^d) (fun i =>
        acc i*2^(4*k)+(∑ b ∈ Finset.range (4*k),if i.testBit b then 2^b else 0)*f i):=by
  intro k
  induction k with
  | zero =>intro _ acc; simp [zck,zcm]
  | succ k ih =>
    intro hk acc
    simp only [zck,List.cons_append,List.nil_append,zcm,bindN_eq,Zh,Zg]
    have h0:Nat.land (word (2^w) (2^d) f) (Uj d w (4*k)) =
        word (2^w) (2^d) (fun i =>(if i.testBit (4*k) then 1 else 0)*f i):=by
      simpa using zcK (k:=0) hw (by omega) f hf
    have h1:=zcK (k:=1) (b:=4*k+1) hw (by omega) f hf
    have h2:=zcK (k:=2) (b:=4*k+2) hw (by omega) f hf
    have h3:=zcK (k:=3) (b:=4*k+3) hw (by omega) f hf
    rw [h0,h1,h2,h3,Z2,Z2,Z2]
    have U9:(if Nat.beq (word (2^w) (2^d) acc) 0 then
          word (2^w) (2^d) (fun i =>((if i.testBit (4*k) then 1 else 0)*f i+(if i.testBit (4*k+1) then 2^1 else 0)*f i) +
            ((if i.testBit (4*k+2) then 2^2 else 0)*f i+(if i.testBit (4*k+3) then 2^3 else 0)*f i))
        else Nat.shiftLeft (word (2^w) (2^d) acc) 4 +
          word (2^w) (2^d) (fun i =>((if i.testBit (4*k) then 1 else 0)*f i+(if i.testBit (4*k+1) then 2^1 else 0)*f i) +
            ((if i.testBit (4*k+2) then 2^2 else 0)*f i+(if i.testBit (4*k+3) then 2^3 else 0)*f i))) =
        word (2^w) (2^d) (fun i =>acc i*2^4 +
          ((if i.testBit (4*k) then 1 else 0)+(if i.testBit (4*k+1) then 2 else 0) +
           (if i.testBit (4*k+2) then 4 else 0)+(if i.testBit (4*k+3) then 8 else 0))*f i):=by
      split_ifs with hz
      · have hw0:=Nat.eq_of_beq_eq_true hz
        have JD:Nat.shiftLeft (word (2^w) (2^d) acc) 4 = 0:=by rw [hw0]; rfl
        have ZM:word (2^w) (2^d) (fun i =>acc i*2^4) = 0:=by
          simpa [ZP,Nat.shiftLeft_eq,ZQ] using JD
        rw [← Nat.zero_add (word (2^w) (2^d) _),← ZM,Z2]
        exact zT fun i _ =>by ring
      · rw [ZP,Nat.shiftLeft_eq,ZQ,Z2]
        exact zT fun i _ =>by ring
    rw [U9,ih (by omega)]
    refine zT fun i _ =>?_
    rw [show 4*(k+1) = 4*k+4 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,Finset.sum_range_succ]
    have VD:2^(4*k+4) = 16*2^(4*k):=by rw [pow_add]; ring
    have hp0:(if i.testBit (4*k) then 2^(4*k) else 0) =
        (if i.testBit (4*k) then 1 else 0)*2^(4*k):=by split_ifs <;> ring
    have hp1:(if i.testBit (4*k+1) then 2^(4*k+1) else 0) =
        (if i.testBit (4*k+1) then 2 else 0)*2^(4*k):=by rw [pow_succ']; split_ifs <;> ring
    have hp2:(if i.testBit (4*k+2) then 2^(4*k+2) else 0) =
        (if i.testBit (4*k+2) then 4 else 0)*2^(4*k):=by rw [pow_succ',pow_succ']; split_ifs <;> ring
    have hp3:(if i.testBit (4*k+3) then 2^(4*k+3) else 0) =
        (if i.testBit (4*k+3) then 8 else 0)*2^(4*k):=by rw [pow_succ',pow_succ',pow_succ']; split_ifs <;> ring
    rw [VD,hp0,hp1,hp2,hp3]; ring
noncomputable def zcn (x0:ℕ):List ℕ → ℕ → ℕ
  | [],acc =>acc
  | m :: ms,acc =>
    zb (if Nat.beq acc 0 then Nat.land x0 m else Nat.add (Nat.shiftLeft acc 1) (Nat.land x0 m)) fun acc' =>
    zcn x0 ms acc'
noncomputable def Fg (d:ℕ) (ms:List ℕ) (x:ℕ):ℕ :=
  let rem:=Nat.mod d 4
  zb x fun x0 =>
  zb (Nat.shiftLeft x0 1) fun x1 =>
  zb (Nat.shiftLeft x0 2) fun x2 =>
  zb (Nat.shiftLeft x0 3) fun x3 =>
  zb (zcn x0 (ms.take rem) 0) fun acc0 =>
  zcm x0 x1 x2 x3 (ms.drop rem) acc0
noncomputable def zrh {d w:ℕ} (hw:0 < w) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    ∀ rem base:ℕ,base+rem ≤ d →
      ∀ acc:ℕ → ℕ,
        zcn (word (2^w) (2^d) f)
          ((List.range rem).reverse.map (fun b =>Uj d w (base+b)))
          (word (2^w) (2^d) acc) =
        word (2^w) (2^d) (fun i =>
          acc i*2^rem+(∑ b ∈ Finset.range rem,if i.testBit (base+b) then 2^b else 0)*f i):=by
  intro rem
  induction rem with
  | zero =>intro base _ acc; simp [zcn]
  | succ r ih =>
    intro base hle acc
    rw [List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,List.map_cons,zcn,bindN_eq]
    have hland:Nat.land (word (2^w) (2^d) f) (Uj d w (base+r)) =
        word (2^w) (2^d) (fun i =>(if i.testBit (base+r) then 1 else 0)*f i):=by
      simpa using zcK (k:=0) hw (by omega) f hf
    have U9:(if Nat.beq (word (2^w) (2^d) acc) 0 then
          Nat.land (word (2^w) (2^d) f) (Uj d w (base+r))
        else Nat.add (Nat.shiftLeft (word (2^w) (2^d) acc) 1)
          (Nat.land (word (2^w) (2^d) f) (Uj d w (base+r)))) =
        word (2^w) (2^d) (fun i =>acc i*2+(if i.testBit (base+r) then 1 else 0)*f i):=by
      rw [hland]; split_ifs with h0
      · have hw0:=Nat.eq_of_beq_eq_true h0
        have JD:Nat.shiftLeft (word (2^w) (2^d) acc) 1 = 0:=by rw [hw0]; rfl
        have ZM:word (2^w) (2^d) (fun i =>acc i*2) = 0:=by
          simpa [ZP,Nat.shiftLeft_eq,ZQ] using JD
        rw [← Nat.zero_add (word (2^w) (2^d) _),← ZM,Z2]
      · rw [Zg,ZP,Nat.shiftLeft_eq,pow_one,ZQ,Z2]
    rw [U9,ih base (by omega)]
    refine zT fun i _ =>?_
    rw [Finset.sum_range_succ,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,← pow_succ']
    split_ifs <;> ring
noncomputable def zfF {d w:ℕ} (hw:0 < w) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    Fg d (JG d w) (word (2^w) (2^d) f) =
      word (2^w) (2^d) (fun i =>i*f i):=by
  unfold Fg JG
  simp only [bindN_eq,Kc,ZN,KH,Zg]
  set rem:=d % 4
  set q:=d/4
  have hdq:4*q+rem = d:=by dsimp only [q,rem]; omega
  have Qm:d - rem = 4*q:=by omega
  have hlen_top:((List.range rem).reverse.map (fun b =>Uj d w (d - rem+b))).length = rem:=by simp
  rw [List.take_left' hlen_top,List.drop_left' hlen_top]
  have h0w:(0:ℕ) = word (2^w) (2^d) (fun _ =>0):=by simp [word]
  rw [h0w,zrh hw f hf rem (d - rem) (by omega),
      zrg hw f hf q (by omega)]
  refine zT fun i hi =>?_
  simp only [Nat.zero_mul,Nat.zero_add]
  have hsplit:∑ b ∈ Finset.range d,(if i.testBit b then 2^b else 0) =
      (∑ b ∈ Finset.range (4*q),if i.testBit b then 2^b else 0) +
      (∑ b ∈ Finset.range rem,if i.testBit (4*q+b) then 2^b else 0)*2^(4*q):=by
    rw [← hdq,Finset.sum_range_add,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> [rw [pow_add,Nat.mul_comm]; simp]
  have hbits:∑ b ∈ Finset.range d,(if i.testBit b then 2^b else 0) = i:=by
    have hrec:∀ k,∑ b ∈ Finset.range k,(if i.testBit b then 2^b else 0) = i % 2^k:=by
      intro k; induction k with
      | zero =>simp [Nat.mod_one]
      | succ k ih =>
        rw [Finset.sum_range_succ,ih,Nat.mod_pow_succ,Nat.testBit,Nat.shiftRight_eq_div_pow,
          Nat.and_comm,Nat.and_one_is_mod,Nat.mul_comm]
        rcases Nat.mod_two_eq_zero_or_one (i/2^k) with h | h <;> simp [h]
    rw [hrec d,Nat.mod_eq_of_lt hi]
  rw [Qm]
  conv_rhs =>arg 1; rw [← hbits,hsplit]
  ring
noncomputable def zi4 {w n:ℕ} (hw:0 < w) {f g:ℕ → ℕ}
    (hf:∀ i < n,f i < 2^(w - 1)) (hg:∀ i < n,g i < 2^(w - 1))
    (hle:∀ i < n,f i ≤ g i) :
    Zq (zm w n*2^(w - 1)) (word (2^w) n f) (word (2^w) n g) = true:=by
  have hw2:2^(w - 1)+2^(w - 1) = 2^w:=by
    have:w = (w - 1)+1:=by omega
    conv_rhs =>rw [this,pow_succ]
    omega
  have htop:zm w n*2^(w - 1) = word (2^w) n (fun _ =>2^(w - 1)):=by
    rw [QG w n hw,ZQ]; exact zT fun _ _ =>Nat.one_mul _
  have htop_fit:∀ i < n,2^(w - 1) < 2^w:=fun _ _ =>by
    have:=Nat.two_pow_pos (w - 1); omega
  have hdiff_le:∀ i < n,f i ≤ g i+2^(w - 1):=fun i hi =>by
    have:=hf i hi; omega
  have hdiff_fit:∀ i < n,g i+2^(w - 1) - f i < 2^w:=fun i hi =>by
    have:=hg i hi; omega
  unfold Zq
  rw [Qy,ZN,Zg,htop,Z2,J4 _ _ _ _ hdiff_le]
  apply zdU.mpr
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and,QI hw _ hdiff_fit,QI hw _ htop_fit]
  by_cases hlt:j/w < n
  · rw [decide_eq_true hlt,Bool.true_and,Bool.true_and]
    by_cases hbit:j % w = w - 1
    · rw [hbit,Nat.testBit_two_pow_self,Bool.and_true]
      have hge:2^(w - 1) ≤ g (j/w)+2^(w - 1) - f (j/w):=by
        have:=hle (j/w) hlt; omega
      have hlt2:=hdiff_fit (j/w) hlt
      rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
      have hq1:(g (j/w)+2^(w - 1) - f (j/w))/2^(w - 1) = 1:=by
        have ha:1 ≤ (g (j/w)+2^(w - 1) - f (j/w))/2^(w - 1) :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos (w - 1))).mpr (by rw [Nat.one_mul]; exact hge)
        have hb:(g (j/w)+2^(w - 1) - f (j/w))/2^(w - 1) < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (w - 1))).mpr (by rw [Nat.two_mul,hw2]; exact hlt2)
        omega
      rw [hq1]; rfl
    · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm hbit),Bool.and_false]
  · simp [hlt]
noncomputable def zlX {w n x:ℕ} (hw:0 < w)
    (h0:Nat.shiftRight x (Nat.mul w n) = 0) :
    x = word (2^w) n (fun i =>ZT w i x):=by
  rw [Qv,Zh,Nat.shiftRight_eq_div_pow,pow_mul] at h0
  have hlt:x < (2^w)^n:=by
    by_contra! hge
    have h1:1 ≤ x/(2^w)^n :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.two_pow_pos w))).mpr (by simpa using hge)
    omega
  clear h0
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at hlt
    have hx0:x = 0:=by omega
    subst hx0; simp [word]
  | succ n ih =>
    rw [pow_succ'] at hlt
    have hdiv_lt:x/2^w < (2^w)^n :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by rwa [Nat.mul_comm])
    have hrec:=ih hdiv_lt
    have hdm:=Nat.div_add_mod x (2^w)
    rw [show n+1 = 1+n by omega,Words.split (2^w) 1 n,word,Finset.sum_range_one,
      pow_zero,Nat.mul_one,pow_one]
    have zfr:word (2^w) n (fun j =>ZT w (1+j) x) =
        word (2^w) n (fun j =>ZT w j (x/2^w)):=by
      apply sum_congr rfl; intro j _
      dsimp only [ZT]
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mul_add,Nat.mul_one,pow_add,
        ← Nat.div_div_eq_div_mul]
    rw [zfr,← hrec]
    dsimp only [ZT]; rw [Nat.mul_zero,Nat.shiftRight_zero]; omega
noncomputable def zi3 {w k n x:ℕ} (hw:0 < w) (hk:k < w)
    (h0:Nat.land x (Nat.mul (zm w n) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub w k)) 1) k)) = 0) :
    ∀ i < n,ZT w i x < 2^k:=by
  intro i hi
  have hltw:ZT w i x < 2^w:=Nat.mod_lt _ (Nat.two_pow_pos w)
  have hmod_eq:ZT w i x = ZT w i x % 2^k:=by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases hbk:b < k
    · rw [decide_eq_true hbk,Bool.true_and]
    · rw [decide_eq_false hbk,Bool.false_and]
      by_cases hbw:b < w
      · have hbit:(Nat.land x (Nat.mul (zm w n) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub w k)) 1) k))).testBit (w*i+b) = false:=by
          rw [h0,Nat.zero_testBit]
        rw [Qy,Nat.testBit_and,Zh,ZP,ZN,ZP,
          ZN,Nat.one_shiftLeft,QG w n hw,ZQ] at hbit
        have YX:∀ j < n,1*((2^(w - k) - 1) <<< k) < 2^w:=fun _ _ =>by
          rw [Nat.one_mul,Nat.shiftLeft_eq]
          have h1:2^(w - k) - 1 < 2^(w - k):=Nat.sub_lt (Nat.two_pow_pos _) (by decide)
          have h2:=Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
          rwa [← pow_add,show w - k+k = w by omega] at h2
        rw [QI hw _ YX] at hbit
        have hd:(w*i+b)/w = i:=by
          rw [Nat.mul_add_div hw,Nat.div_eq_of_lt hbw,Nat.add_zero]
        have hm:(w*i+b) % w = b:=by
          rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hbw]
        have hmt:((2^(w - k) - 1) <<< k).testBit b = true:=by
          rw [Nat.testBit_shiftLeft,decide_eq_true (by omega:k ≤ b),Bool.true_and,
            Nat.testBit_two_pow_sub_one,decide_eq_true (by omega:b - k < w - k)]
        rw [hd,hm,decide_eq_true hi,Bool.true_and,Nat.one_mul,hmt,Bool.and_true] at hbit
        dsimp only [ZT]
        rw [Nat.testBit_mod_two_pow,decide_eq_true hbw,Bool.true_and,Nat.testBit_shiftRight,hbit]
      · exact Nat.testBit_lt_two_pow (hltw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hmod_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
noncomputable def K5 {w L n:ℕ} (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^w) :
    Nat.land (word (2^w) L f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) =
      word (2^w) n (fun i =>if i < L then f i else 0):=by
  rw [Qy,ZN,ZP,Zh,Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  by_cases h:n ≤ L
  · have hdim:L = n+(L - n):=by omega
    have hlo:=QD (2^w) n f (Nat.two_pow_pos w) (fun i hi =>hf i (by omega))
    rw [hdim,Words.split (2^w) n (L - n),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo]
    exact zT fun i hi =>by rw [if_pos (by omega)]
  · have hlt:L ≤ n:=by omega
    have hlo:=QD (2^w) L f (Nat.two_pow_pos w) hf
    have hpow_le:(2^w)^L ≤ (2^w)^n:=Nat.pow_le_pow_right (Nat.two_pow_pos w) hlt
    rw [Nat.mod_eq_of_lt (hlo.trans_le hpow_le),Z9 hlt]
noncomputable def EY {w L k:ℕ} (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^w) :
    Nat.shiftRight (word (2^w) L f) (Nat.mul w k) =
      word (2^w) (L - k) (fun i =>f (k+i)):=by
  rw [Qv,Zh,Nat.shiftRight_eq_div_pow,pow_mul]
  by_cases h:k ≤ L
  · have hdim:L = k+(L - k):=by omega
    have hlo:=QD (2^w) k f (Nat.two_pow_pos w) (fun i hi =>hf i (by omega))
    conv_lhs =>rw [hdim,Words.split (2^w) k (L - k),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt hlo,Nat.zero_add]
  · have hlt:L ≤ k:=by omega
    have hlo:=QD (2^w) L f (Nat.two_pow_pos w) hf
    have hpow_le:(2^w)^L ≤ (2^w)^k:=Nat.pow_le_pow_right (Nat.two_pow_pos w) hlt
    rw [Nat.div_eq_of_lt (hlo.trans_le hpow_le),show L - k = 0 by omega]; simp [word]
noncomputable def Ft {w L k:ℕ} (f:ℕ → ℕ) :
    Nat.shiftLeft (word (2^w) L f) (Nat.mul w k) =
      word (2^w) (k+L) (fun i =>if i < k then 0 else f (i - k)):=by
  rw [ZP,Zh,Nat.shiftLeft_eq,pow_mul,Words.split (2^w) k L]
  have hz:word (2^w) k (fun i =>if i < k then 0 else f (i - k)) = 0:=by
    apply Finset.sum_eq_zero; intro i hi; dsimp only; rw [if_pos (Finset.mem_range.mp hi),Nat.zero_mul]
  rw [hz,Nat.zero_add,Nat.mul_comm]
  refine congrArg ((2^w)^k * ·) (zT fun j _ =>?_)
  rw [if_neg (by omega),Nat.add_sub_cancel_left]
noncomputable def zcJ {w n:ℕ} (hn:0 < n) (f:ℕ → ℕ) (c:ℕ) :
    Nat.add (word (2^w) n f) c = word (2^w) n (fun i =>if i = 0 then f 0+c else f i):=by
  rw [Zg,show n = 1+(n - 1) by omega,Words.split (2^w) 1 (n - 1),
    Words.split (2^w) 1 (n - 1)]
  simp only [word,Finset.sum_range_one,pow_zero,Nat.mul_one,↓reduceIte]
  have hr:(∑ i ∈ range (n - 1),(if 1+i = 0 then f 0+c else f (1+i))*(2^w)^i) =
      ∑ i ∈ range (n - 1),f (1+i)*(2^w)^i:=by
    apply Finset.sum_congr rfl; intro i _; rw [if_neg (by omega)]
  rw [hr]; ring
noncomputable def F8:ℕ → List ℕ → ℕ → ℕ
  | _,[],x =>x
  | h,m :: ms,x =>
    zb x fun x =>
    zb (Nat.land (Nat.lor x (Nat.shiftRight x h)) m) fun r =>
    F8 (Nat.mul 2 h) ms r
set_option maxHeartbeats 900000 in
noncomputable def zmJ (d h:ℕ) (hh:0 < h) (f:ℕ → ℕ) (hf:∀ i < 2^d,f i < 2^h) :
    F8 h (Vn d (2*h) (2*h)) (word (2^(2*h)) (2^d) f) = word (2^h) (2^d) f:=by
  induction d generalizing h f with
  | zero =>simp [Vn,F8,word]
  | succ d ih =>
    let a:=fun i =>f (2*i)
    let b:=fun i =>f (2*i+1)
    have ha:∀ i < 2^d,a i < 2^h:=fun i hi =>hf _ (by rw [pow_succ']; omega)
    have hb:∀ i < 2^d,b i < 2^h:=fun i hi =>hf _ (by rw [pow_succ']; omega)
    have hh2:2^h ≤ (2:ℕ)^(2*h):=Nat.pow_le_pow_right (by decide) (by omega)
    have hh4:2^(2*h) ≤ (2:ℕ)^(2*(2*h)):=Nat.pow_le_pow_right (by decide) (by omega)
    have fit:∀ i < 2^d,a i+b i*2^h < 2^(2*h):=fun i hi =>by
      rw [two_mul,pow_add]; nlinarith [ha i hi,hb i hi]
    let w:=2*(2*h)
    let g:=fun i =>a i+b i*2^(2*h)
    have hw:0 < w:=by unfold w; omega
    have hg:∀ i < 2^d,g i < 2^w:=fun i hi =>by
      unfold g w; rw [two_mul (2*h),pow_add]; nlinarith [(ha i hi).trans_le hh2,(hb i hi).trans_le hh2]
    rw [Vn,F8,bindN_eq,bindN_eq,pow_succ',ShiftPack.word_pair_group,ShiftPack.word_pair_group]
    change F8 (2*h) (Vn d w w)
      ((word (2^w) (2^d) g ||| (word (2^w) (2^d) g >>> h)) &&& Yj d w (2*h)) = _
    rw [Kz,Nat.and_or_distrib_right]
    have lo:=VT (n:=2^d) (s:=0) (k:=2*h) hw (by unfold w;omega) g hg
    simp only [Nat.shiftRight_zero] at lo
    rw [lo,VT hw (by unfold w;omega) g hg]
    have he:word (2^w) (2^d) (fun i =>g i % 2^(2*h)) = word (2^w) (2^d) a:=by
      refine zT fun i hi =>?_
      dsimp [g]; rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ((ha i hi).trans_le hh2)]
    have ho:word (2^w) (2^d) (fun i =>(g i >>> h) % 2^(2*h)) =
        word (2^w) (2^d) (fun i =>b i*2^h):=by
      refine zT fun i hi =>?_
      have hp:b i*2^h < 2^(2*h):=by have:=fit i hi; omega
      rw [Nat.shiftRight_eq_div_pow,show g i = a i+(b i*2^h)*2^h by unfold g; rw [two_mul,pow_add,Nat.mul_assoc],
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos h),Nat.div_eq_of_lt (ha i hi),Nat.zero_add,Nat.mod_eq_of_lt hp]
    rw [he,ho]
    refine Eq.trans (congrArg (F8 (2*h) (Vn d w w)) ?_) (ih (2*h) (by omega) _ fit)
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or,QI hw _ (fun i hi =>(ha i hi).trans_le (hh2.trans hh4)),
      QI hw _ (fun i hi =>lt_of_le_of_lt (Nat.le_add_left _ _) ((fit i hi).trans_le hh4)),
      QI hw _ (fun i hi =>(fit i hi).trans_le hh4)]
    by_cases hj:j/w < 2^d
    · simp only [hj,decide_true,Bool.true_and,← Nat.testBit_or]
      rw [Nat.or_comm,Nat.mul_comm (b _),← Nat.two_pow_add_eq_or_of_lt (ha _ hj),Nat.add_comm]
    · simp [hj]
noncomputable def zbC (W:ℕ) (msSh:List ℕ) (evMask:ℕ) (x:ℕ):ℕ :=
  zb x fun x =>
  zb (Nat.add (Nat.land x evMask) (Nat.land (Nat.shiftRight x W) evMask)) fun s =>
  F8 W msSh s
noncomputable def znO {d W L:ℕ} (hW:0 < W) (h2L:2*L ≤ 2^(d+1)) (f:ℕ → ℕ)
    (hf:∀ i < L,f (2*i)+f (2*i+1) < 2^W) :
    zbC W (Vn d (Nat.mul 2 W) (Nat.mul 2 W)) (Yj d (Nat.mul 2 W) W) (word (2^W) (2*L) f) =
      word (2^W) L (fun i =>f (2*i)+f (2*i+1)):=by
  have zfb:L ≤ 2^d:=by rw [pow_succ'] at h2L; omega
  have YX:∀ i < 2^d,(if i < L then f (2*i) else 0) < 2^W ∧
      (if i < L then f (2*i+1) else 0) < 2^W:=fun i _ =>by
    split_ifs with hi
    · have:=hf i hi; omega
    · exact ⟨Nat.two_pow_pos W,Nat.two_pow_pos W⟩
  have zb1:word (2^W) (2*L) f =
      word (2^(2*W)) (2^d) (fun i =>(if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^W):=by
    rw [Z9 h2L,show 2^(d+1) = 2^d*2 by rw [pow_succ],word_pair_group,← pow_add,show W+W = 2*W by omega]
    refine zT fun i _ =>?_
    by_cases h:i < L
    · rw [if_pos h,if_pos h,if_pos (by omega),if_pos (by omega)]
    · rw [if_neg h,if_neg h,if_neg (by omega),if_neg (by omega)]
  have hpair_fit:∀ i < 2^d,
      (if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^W < 2^(2*W):=fun i hi =>by
    have h1:=(YX i hi).1; have h2:=(YX i hi).2
    have hmul:((if i < L then f (2*i+1) else 0)+1)*2^W ≤ 2^W*2^W :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul,Nat.one_mul] at hmul
    have h2W:2^W*2^W = 2^(2*W):=by rw [← pow_add,Nat.two_mul]
    omega
  unfold zbC
  simp only [bindN_eq,Zg,Qy,Qv,Zh]
  rw [zb1,Kz,
    show word (2^(2*W)) (2^d) (fun i =>(if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^W) &&&
      word (2^(2*W)) (2^d) (fun _ =>2^W - 1) = word (2^(2*W)) (2^d) (fun i =>if i < L then f (2*i) else 0) by
      have h:=VT (w:=2*W) (n:=2^d) (s:=0) (k:=W) (by omega) (by omega) _ hpair_fit
      simp only [Nat.shiftRight_zero] at h
      refine h.trans (zT fun i hi =>?_)
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (YX i hi).1],
    show (word (2^(2*W)) (2^d) (fun i =>(if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^W) >>> W) &&&
      word (2^(2*W)) (2^d) (fun _ =>2^W - 1) = word (2^(2*W)) (2^d) (fun i =>if i < L then f (2*i+1) else 0) by
      have h:=VT (w:=2*W) (n:=2^d) (s:=W) (k:=W) (by omega) (by omega) _ hpair_fit
      refine h.trans (zT fun i hi =>?_)
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
        Nat.div_eq_of_lt (YX i hi).1,Nat.zero_add,Nat.mod_eq_of_lt (YX i hi).2],
    Z2,zmJ d W hW _ (fun i _ =>by
      split_ifs with h; exact hf i h; exact Nat.two_pow_pos W)]
  rw [Z9 zfb]
  refine zT fun i _ =>by split_ifs <;> simp
noncomputable def zaG {d w c:ℕ} (hw:0 < w) (hc:1 ≤ c) (f:ℕ → ℕ)
    (hf:∀ i < 2^d,f i < 2^w) :
    VI w (c*w) (Q8 d w (c*w)) (word (2^w) (2^d) f) =
      word (2^w) (2^d*c) (fun j =>if j % c = 0 then f (j/c) else 0):=by
  rw [zeF d w (c*w) hw (Nat.le_mul_of_pos_left w hc) f hf,
    zgc (2^w) c (2^d),← pow_mul,Nat.mul_comm w c]
  refine zT fun i _ =>?_
  unfold word
  symm
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.add_zero,Nat.mul_mod_left,↓reduceIte,Nat.mul_div_cancel _ (by omega:0 < c),pow_zero,Nat.mul_one]
  · intro r hr hne
    have hrlt:=Finset.mem_range.mp hr
    have Ye:(i*c+r) % c = r:=by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hrlt]
    dsimp only; rw [if_neg (by rw [Ye]; exact hne),Nat.zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
noncomputable def zgQ {q:ℕ} (hq:ScanData.EffMod q) :
    1 ≤ BaseSieve.scaleOf q ∧ BaseSieve.scaleOf q ≤ 4 ∧ BaseSieve.scaleOf q ∣ CoarseShort.zw ∧ 2 ≤ q:=by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
end BitCore
end
section
namespace ScalarGuard
open Finset Words ShiftPack Edges LogShort Center AtomTuples BinTransfer CoarseShort BaseSieve BitCore
noncomputable def zo (s k:ℕ):ℕ :=
  if k = 1 then zw/s else (1361472 - k*origin)/s+1
noncomputable def zp (s k:ℕ):ℕ :=
  if k = 1 then zw/s else (1361406 - k*origin)/s+1
noncomputable def L_c (s k c:ℕ):ℕ :=
  (zp s k+c - 1)/c
noncomputable def zV (s:ℕ):ℕ :=
  if s = 4 then 27 else 26
noncomputable def Y2 (s k:ℕ):ℕ :=
  match s,k with
  | 1,1 =>4095  | 1,2 =>8388607  | 1,3 =>33554431  | 1,4 =>9000000  | 1,5 =>2500000 | 1,6 =>250000 | 1,7 =>20000
  | 2,1 =>8191  | 2,2 =>16777215 | 2,3 =>67108863  | 2,4 =>18000000 | 2,5 =>4500000 | 2,6 =>450000 | 2,7 =>20000
  | 3,1 =>16383 | 3,2 =>33554431 | 3,3 =>67108863  | 3,4 =>26000000 | 3,5 =>7000000 | 3,6 =>600000 | 3,7 =>20000
  | 4,1 =>16383 | 4,2 =>33554431 | 4,3 =>134217727 | 4,4 =>35000000 | 4,5 =>9000000 | 4,6 =>800000 | 4,7 =>20000
  | _,_ =>134217727
noncomputable def zaE (q B:ℕ) (bin:ℕ → ℕ) (k c i:ℕ) :
    count q B bin k c i ≤ count 1 B bin k 0 i:=by
  rw [Pg,Pg]
  apply Finset.sum_le_sum; intro t _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1,by rw [Nat.mod_one,Nat.mod_one]⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl
noncomputable def zbq (B:ℕ) (bin:ℕ → ℕ) (k1 k2 i:ℕ) :
    count 1 B bin (k1+k2) 0 i =
      ∑ j ∈ range (i+1),count 1 B bin k1 0 j*count 1 B bin k2 0 (i - j):=by
  classical
  simp_rw [Pg,Nat.mod_one,and_true]
  let eqv:=finSumFinEquiv (m:=k1) (n:=k2)
  let e:zf B (k1+k2) ≃ zf B k1 × zf B k2 :=
    { toFun:=fun t =>(fun a =>t (eqv (Sum.inl a)),fun b =>t (eqv (Sum.inr b)))
      invFun:=fun p x =>match eqv.symm x with | Sum.inl a =>p.1 a | Sum.inr b =>p.2 b
      left_inv:=fun t =>funext fun x =>by
        cases h:eqv.symm x with
        | inl a =>
          dsimp only; rw [h]; change t (eqv (Sum.inl a)) = t x
          rw [← h,Equiv.apply_symm_apply]
        | inr b =>
          dsimp only; rw [h]; change t (eqv (Sum.inr b)) = t x
          rw [← h,Equiv.apply_symm_apply]
      right_inv:=fun ⟨t1,t2⟩ =>Prod.ext (funext fun a =>by simp) (funext fun b =>by simp) }
  have hbij:(∑ t:zf B (k1+k2),if index bin t = i then 1 else 0) =
      ∑ p:zf B k1 × zf B k2,if index bin p.1+index bin p.2 = i then 1 else 0:=by
    refine Fintype.sum_equiv e _ _ fun t =>?_
    have zE:index bin t = index bin (e t).1+index bin (e t).2:=by
      unfold index
      rw [← Equiv.sum_comp eqv,Fintype.sum_sum_type]
      rfl
    rw [zE]
  rw [hbij,Fintype.sum_prod_type]
  have hrhs:(∑ j ∈ range (i+1),
      (∑ t1:zf B k1,if index bin t1 = j then 1 else 0) *
      (∑ t2:zf B k2,if index bin t2 = i - j then 1 else 0)) =
      ∑ t1:zf B k1,∑ t2:zf B k2,
        ∑ j ∈ range (i+1),(if index bin t1 = j then 1 else 0)*(if index bin t2 = i - j then 1 else 0):=by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t1 _ =>Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun t1 _ =>Finset.sum_congr rfl fun t2 _ =>?_
  dsimp only
  by_cases hle:index bin t1 ≤ i
  · rw [Finset.sum_eq_single (index bin t1)]
    · rw [if_pos rfl,Nat.one_mul]
      by_cases h2:index bin t2 = i - index bin t1
      · rw [if_pos h2,if_pos (by omega)]
      · rw [if_neg h2,if_neg (by omega)]
    · intro j _ hj; rw [if_neg (Ne.symm hj),Nat.zero_mul]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [if_neg (by omega)]; symm
    apply Finset.sum_eq_zero; intro j hj
    have hjlt:=Finset.mem_range.mp hj
    rw [if_neg (by omega),Nat.zero_mul]
noncomputable def zf6 {q B:ℕ} (hq:0 < q) (hdvd:q ∣ zh^6) (bin:ℕ → ℕ) (i:ℕ) :
    ∑ a ∈ (range q).filter (·.Coprime q),count q B bin 1 a i = count 1 B bin 1 0 i:=by
  classical
  simp_rw [Pg,Nat.mod_one,and_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ =>?_
  have Yf:(YQ t).Coprime q:=by
    have htw:(YQ t).Coprime zh:=by
      unfold YQ
      have h1:∀ j:Fin 1,(value (t j)).Coprime zh:=fun j =>by unfold value; exact (t j).prop.2
      simpa using h1 0
    exact (htw.pow_right 6).coprime_dvd_right hdvd
  have hcop_mod:(YQ t % q).Coprime q:=(coprime_mod_left_iff _ _).mpr Yf
  have hmem:YQ t % q ∈ (range q).filter (·.Coprime q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),hcop_mod⟩
  rw [Finset.sum_eq_single (YQ t % q)]
  · simp [Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
  · intro a ha hne
    have halt:a < q:=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    rw [Nat.mod_eq_of_lt halt,if_neg (fun h =>hne h.2.symm)]
  · intro habs; exact absurd hmem habs
noncomputable def IU {s:ℕ} (hs:0 < s) (YW:s ∣ zw) {q c i:ℕ}
    (hi:zw/s ≤ i):count q B (zc s) 1 c i = 0:=by
  rw [Pg]
  apply Finset.sum_eq_zero; intro t _
  let ha:=t 0
  have hle:value ha ≤ B:=Nat.lt_succ_iff.mp ha.val.isLt
  have Qo:0 < value ha:=zcH ha
  have htop:YP (value ha) ≤ F0:=by
    by_contra! hgt
    have h1:=(TilesChecked.cutoff (by decide:F0+1 ≤ 1378559) Qo).mpr hgt
    have h2:=FoldCore.edge_top1_succ_gt
    omega
  have hcbin_lt:zc s (value ha) < zw/s:=by
    unfold zc
    have Qm:YP (value ha) - origin < zw:=by
      dsimp only [origin,F0,zw] at *; omega
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    obtain ⟨m,hm⟩:=YW
    rw [hm,Nat.mul_div_cancel_left _ hs,Nat.mul_comm,← hm]; exact Qm
  have zE:index (zc s) t = zc s (value ha):=by unfold index; simp [ha]
  rw [if_neg (by omega)]
noncomputable def Fz {s i:ℕ} :
    count 1 B (zc (2*s)) 1 0 i = count 1 B (zc s) 1 0 (2*i)+count 1 B (zc s) 1 0 (2*i+1):=by
  classical
  simp_rw [Pg,Nat.mod_one,and_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ =>?_
  have YW:zc (2*s) (value (t 0)) = zc s (value (t 0))/2:=by
    unfold zc; rw [Nat.div_div_eq_div_mul,Nat.mul_comm]
  have hi4:index (zc (2*s)) t = zc s (value (t 0))/2:=by unfold index; simp [YW]
  have hi2:index (zc s) t = zc s (value (t 0)):=by unfold index; simp
  rw [hi4,hi2]; split_ifs <;> omega
noncomputable def Pf {q a i:ℕ} (hq:ScanData.EffMod q) (ha:a < q) (hi:i < zw/scaleOf q) :
    count q B (zc (scaleOf q)) 1 a i < 256:=by
  have hqpos:0 < q:=(Center.effMod_props hq).1
  have hspos:0 < scaleOf q:=(zgQ hq).1
  have YW:scaleOf q ∣ zw:=(zgQ hq).2.2.1
  rw [← FoldCore.cellCount_eq_count hspos ha hi YW]
  have hle:=FoldCore.cellCount_le q (FoldCore.eRaw (origin+scaleOf q*i)+1)
    (FoldCore.eRaw (origin+scaleOf q*(i+1)) - FoldCore.eRaw (origin+scaleOf q*i)) a hqpos
  have hgap:=FoldCore.eRaw_gap (j:=origin+scaleOf q*i) (s:=scaleOf q)
    (Nat.le_add_right _ _) (by
      have:scaleOf q*(i+1) ≤ zw:=by
        obtain ⟨m,hm⟩:=YW; rw [hm,Nat.mul_div_cancel_left _ hspos] at hi
        rw [hm]; exact Nat.mul_le_mul_left _ hi
      have hmul:scaleOf q*(i+1) = scaleOf q*i+scaleOf q:=by ring
      dsimp only [origin,zw] at *; omega)
  have hidx_eq:origin+scaleOf q*(i+1) = origin+scaleOf q*i+scaleOf q:=by ring
  rw [hidx_eq] at hle ⊢
  have hdiv_le:(FoldCore.eRaw (origin+scaleOf q*i+scaleOf q) - FoldCore.eRaw (origin+scaleOf q*i))/q ≤
      (2605*scaleOf q)/q:=Nat.div_le_div_right hgap
  have Vs:(2605*scaleOf q)/q+1 < 256:=by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega
noncomputable def Ij (ms:List ℕ) (q:ℕ):List ℕ → ℕ → ℕ
  | [],acc =>acc
  | a :: rest,acc =>
    zb (Nat.add acc (VI 8 16 ms (JK q a))) fun acc' =>
    Ij ms q rest acc'
noncomputable def Ea (msSh:List ℕ) (evMask:ℕ) (x:ℕ):ℕ :=
  zb x fun x =>
  zb (Nat.add (Nat.land x evMask) (Nat.land (Nat.shiftRight x 16) evMask)) fun s =>
  za5 32 16 msSh s
noncomputable def Jy (L cap w:ℕ):Bool :=
  zb (Nat.mul (zm 80 L) cap) fun capW =>
  zb (Nat.shiftLeft (zm 80 L) 79) fun topW =>
  Zq topW w capW
noncomputable def F6 (s c1 c2 c3 c4 c5 c6 c7:ℕ) (f1:ℕ):Bool :=
  zb f1 fun f1 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 2))) 1) fun m2 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 3))) 1) fun m3 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 4))) 1) fun m4 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 5))) 1) fun m5 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 6))) 1) fun m6 =>
  zb (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 7))) 1) fun m7 =>
  zb (Nat.land (Nat.mul f1 f1) m2) fun f2 =>
  zb (Nat.land (Nat.mul f1 (Nat.land f2 m3)) m3) fun f3 =>
  zb (Nat.land f2 m4) fun UW =>
  zb (Nat.land (Nat.mul UW UW) m4) fun f4 =>
  zb (Nat.land f4 m5) fun Iu =>
  zb (Nat.land (Nat.mul (Nat.land f1 m5) Iu) m5) fun f5 =>
  zb (Nat.land f3 m6) fun UX =>
  zb (Nat.land (Nat.mul UX UX) m6) fun f6 =>
  zb (Nat.land (Nat.mul (Nat.land f1 m7) (Nat.land f6 m7)) m7) fun f7 =>
  Jy (zo s 1) c1 f1 &&
  Jy (zo s 2) c2 f2 &&
  Jy (zo s 3) c3 f3 &&
  Jy (zo s 4) c4 f4 &&
  Jy (zo s 5) c5 f5 &&
  Jy (zo s 6) c6 f6 &&
  Jy (zo s 7) c7 f7 &&
  Jy (zo s 4) 32767 UW &&
  Jy (zo s 6) 1023 UX &&
  Jy (zo s 5) 524287 Iu
noncomputable def JV (q:ℕ):List ℕ :=
  (List.range q).filter (fun a =>Nat.beq (Nat.gcd a q) 1)
noncomputable def zc8:Bool :=
  zd (Q8 20 8 16) fun EE =>
  zb (Ij EE 21 (JV 21) 0) fun zcv =>
  zd (Q8 20 16 80) fun ED =>
  zb (VI 16 80 ED zcv) fun s1 =>
  F6 1 4095 8388607 33554431 9000000 2500000 250000 20000 s1
noncomputable def zc9:Bool :=
  zd (Q8 20 8 16) fun EE =>
  zb (Ij EE 21 (JV 21) 0) fun zcv =>
  zd (Vn 19 32 16) fun sh19 =>
  zb (Yj 19 32 16) fun ev19 =>
  zb (Ea sh19 ev19 zcv) fun zfP =>
  zd (Q8 19 16 80) fun ED =>
  zb (VI 16 80 ED zfP) fun s2 =>
  F6 2 8191 16777215 67108863 18000000 4500000 450000 20000 s2
noncomputable def zda:Bool :=
  zd (Q8 18 8 16) fun EE =>
  zb (Ij EE 49 (JV 49) 0) fun zs8 =>
  zd (Q8 18 16 80) fun ED =>
  zb (VI 16 80 ED zs8) fun s3 =>
  F6 3 16383 33554431 67108863 26000000 7000000 600000 20000 s3
noncomputable def zev:Bool :=
  zd (Q8 20 8 16) fun EE =>
  zb (Ij EE 21 (JV 21) 0) fun zcv =>
  zd (Vn 19 32 16) fun sh19 =>
  zb (Yj 19 32 16) fun ev19 =>
  zb (Ea sh19 ev19 zcv) fun zfP =>
  zd (Vn 18 32 16) fun sh18 =>
  zb (Yj 18 32 16) fun ev18 =>
  zb (Ea sh18 ev18 zfP) fun zs9 =>
  zd (Q8 18 16 80) fun ED =>
  zb (VI 16 80 ED zs9) fun s4 =>
  F6 4 16383 33554431 134217727 35000000 9000000 800000 20000 s4
noncomputable def zd6 {α:Type}:PUnit → α → α
  | PUnit.unit,x =>x
noncomputable def zfU {α:Type} (u:PUnit) (x:α):zd6 u x = x:=by
  cases u; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfT:{_u:PUnit // zev = true}:=⟨(),by decide +kernel⟩
noncomputable def zte:zev = true:=zfT.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfS:{_u:PUnit // zd6 zfT.val zda = true}:=⟨(),by decide +kernel⟩
noncomputable def ztd:zda = true:=(zfU zfT.val zda).symm.trans zfS.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfR:{_u:PUnit // zd6 zfS.val zc9 = true}:=⟨(),by decide +kernel⟩
noncomputable def ztc:zc9 = true:=(zfU zfS.val zc9).symm.trans zfR.property
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zk0:{_u:PUnit // zd6 zfR.val zc8 = true}:=⟨(),by decide +kernel⟩
noncomputable def ztb:zc8 = true:=(zfU zfR.val zc8).symm.trans zk0.property
noncomputable def zk9 {d q:ℕ} (hq:ScanData.EffMod q) (hdvd:q ∣ zh^6)
    (VD:zw/scaleOf q ≤ 2^d) :
    Ij (Q8 d 8 16) q (JV q) 0 =
      word (2^16) (zw/scaleOf q) (count 1 B (zc (scaleOf q)) 1 0):=by
  have hgen:∀ (l:List ℕ) (acc:ℕ → ℕ),
      (∀ a ∈ l,a < q ∧ a.Coprime q) →
      Ij (Q8 d 8 16) q l (word (2^16) (zw/scaleOf q) acc) =
        word (2^16) (zw/scaleOf q) (fun i =>acc i+(l.map (fun a =>count q B (zc (scaleOf q)) 1 a i)).sum):=by
    intro l
    induction l with
    | nil =>intro acc _; simp [Ij]
    | cons a t ih =>
      intro acc hmem
      have ha:=hmem a (List.mem_cons_self ..)
      have hbw:=IS hq ha.1 ha.2
      have hfit8:∀ i < 2^d,(if i < zw/scaleOf q then count q B (zc (scaleOf q)) 1 a i else 0) < 2^8:=by
        intro i _
        split_ifs with hi
        · exact Pf hq ha.1 hi
        · decide
      have hexp:VI 8 16 (Q8 d 8 16) (JK q a) =
          word (2^16) (zw/scaleOf q) (count q B (zc (scaleOf q)) 1 a):=by
        rw [hbw,Z9 VD,zeF d 8 16 (by decide) (by decide) _ hfit8,← Z9 VD]
      unfold Ij
      rw [bindN_eq,Zg,hexp,Z2,ih _ (fun b hb =>hmem b (List.mem_cons_of_mem a hb))]
      refine zT fun i _ =>?_
      simp [Nat.add_assoc]
  have JD:word (2^16) (zw/scaleOf q) (fun _ =>0) = 0:=by simp [word]
  have hu_mem:∀ a ∈ JV q,a < q ∧ a.Coprime q:=by
    intro a ha
    unfold JV at ha
    rw [List.mem_filter,List.mem_range] at ha
    exact ⟨ha.1,Nat.eq_of_beq_eq_true ha.2⟩
  conv_lhs =>rw [← JD]
  rw [hgen (JV q) (fun _ =>0) hu_mem]
  refine zT fun i _ =>?_
  rw [Nat.zero_add,← zf6 (Center.effMod_props hq).1 hdvd]
  have hnodup:(JV q).Nodup:=(List.nodup_range).filter _
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr ?_ fun _ _ =>rfl
  ext a
  simp only [List.mem_toFinset,JV,List.mem_filter,List.mem_range,Finset.mem_filter,Finset.mem_range]
  simp [Nat.Coprime,Nat.beq_eq_true_eq]
noncomputable def zgY {d L:ℕ} (h2L:2*L ≤ 2^(d+1)) (f:ℕ → ℕ)
    (hf:∀ i < L,f (2*i)+f (2*i+1) < 2^16)
    (hf0:∀ i,2*L ≤ i → f i = 0) :
    Ea (Vn d 32 16) (Yj d 32 16) (word (2^16) (2*L) f) =
      word (2^16) L (fun i =>f (2*i)+f (2*i+1)):=by
  have zfb:L ≤ 2^d:=by rw [pow_succ'] at h2L; omega
  have YX:∀ i < 2^d,(if i < L then f (2*i) else 0) < 2^16 ∧
      (if i < L then f (2*i+1) else 0) < 2^16:=fun i _ =>by
    split_ifs with hi
    · have:=hf i hi; omega
    · exact ⟨Nat.two_pow_pos 16,Nat.two_pow_pos 16⟩
  have zb1:word (2^16) (2*L) f =
      word (2^32) (2^d) (fun i =>(if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^16):=by
    rw [Z9 h2L,show 2^(d+1) = 2^d*2 by rw [pow_succ],BitCore.word_pair_group]
    refine zT fun i hi =>?_
    by_cases h:i < L
    · rw [if_pos h,if_pos h,if_pos (by omega),if_pos (by omega)]
    · rw [if_neg h,if_neg h,Nat.zero_mul,Nat.add_zero]
      split_ifs <;> first | omega | simp [hf0 _ (by omega)]
  have hpair_fit:∀ i < 2^d,
      (if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^16 < 2^32:=fun i hi =>by
    have h1:=(YX i hi).1; have h2:=(YX i hi).2
    have hmul:((if i < L then f (2*i+1) else 0)+1)*2^16 ≤ 2^16*2^16 :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul,Nat.one_mul] at hmul
    have h32:2^16*2^16 = 2^32:=by decide +kernel
    omega
  unfold Ea
  simp only [bindN_eq,Zg,Qy,Qv]
  rw [zb1,Kz,
    show word (2^32) (2^d) (fun i =>(if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^16) &&&
      word (2^32) (2^d) (fun _ =>2^16 - 1) = word (2^32) (2^d) (fun i =>if i < L then f (2*i) else 0) by
      have h:=VT (w:=32) (n:=2^d) (s:=0) (k:=16) (by decide) (by decide) _ hpair_fit
      simp only [Nat.shiftRight_zero] at h
      refine h.trans (zT fun i hi =>?_)
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (YX i hi).1],
    show (word (2^32) (2^d) (fun i =>(if i < L then f (2*i) else 0)+(if i < L then f (2*i+1) else 0)*2^16) >>> 16) &&&
      word (2^32) (2^d) (fun _ =>2^16 - 1) = word (2^32) (2^d) (fun i =>if i < L then f (2*i+1) else 0) by
      have h:=VT (w:=32) (n:=2^d) (s:=16) (k:=16) (by decide) (by decide) _ hpair_fit
      refine h.trans (zT fun i hi =>?_)
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos 16),
        Nat.div_eq_of_lt (YX i hi).1,Nat.zero_add,Nat.mod_eq_of_lt (YX i hi).2],
    Z2,zfZ,Pd d 32 16 (by decide) (by decide) _ (fun i hi =>by
      split_ifs with h; exact hf i h; exact Nat.two_pow_pos 16)]
  rw [Z9 zfb]
  refine zT fun i _ =>by split_ifs <;> simp
noncomputable def zmz {s c1 c2 c3 c4 c5 c6 c7 f1:ℕ}
    (hok:F6 s c1 c2 c3 c4 c5 c6 c7 f1 = true) :
    ∃ m2 m3 m4 m5 m6 m7 f2 f3 UW f4 Iu f5 UX f6 f7,
      m2 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 2))) 1 ∧
      m3 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 3))) 1 ∧
      m4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 4))) 1 ∧
      m5 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 5))) 1 ∧
      m6 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 6))) 1 ∧
      m7 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 7))) 1 ∧
      f2 = Nat.land (Nat.mul f1 f1) m2 ∧
      f3 = Nat.land (Nat.mul f1 (Nat.land f2 m3)) m3 ∧
      UW = Nat.land f2 m4 ∧
      f4 = Nat.land (Nat.mul UW UW) m4 ∧
      Iu = Nat.land f4 m5 ∧
      f5 = Nat.land (Nat.mul (Nat.land f1 m5) Iu) m5 ∧
      UX = Nat.land f3 m6 ∧
      f6 = Nat.land (Nat.mul UX UX) m6 ∧
      f7 = Nat.land (Nat.mul (Nat.land f1 m7) (Nat.land f6 m7)) m7 ∧
      Jy (zo s 1) c1 f1 = true ∧
      Jy (zo s 2) c2 f2 = true ∧
      Jy (zo s 3) c3 f3 = true ∧
      Jy (zo s 4) c4 f4 = true ∧
      Jy (zo s 5) c5 f5 = true ∧
      Jy (zo s 6) c6 f6 = true ∧
      Jy (zo s 7) c7 f7 = true ∧
      Jy (zo s 4) 32767 UW = true ∧
      Jy (zo s 6) 1023 UX = true ∧
      Jy (zo s 5) 524287 Iu = true:=by
  have step:∀ {x:ℕ} {g:ℕ → Bool} {Q:Prop},
      zb x g = true → (∀ y,y = x → g y = true → Q) → Q:=by
    intro x g Q h cont; rw [bindN_eq] at h; exact cont x rfl h
  unfold F6 at hok
  apply step hok; clear hok; intro f1' hf1 h0; subst hf1
  apply step h0; clear h0; intro m2 hm2 h1
  apply step h1; clear h1; intro m3 hm3 h2
  apply step h2; clear h2; intro m4 hm4 h3
  apply step h3; clear h3; intro m5 hm5 h4
  apply step h4; clear h4; intro m6 hm6 h5
  apply step h5; clear h5; intro m7 hm7 h6
  apply step h6; clear h6; intro f2 hf2 h7
  apply step h7; clear h7; intro f3 hf3 h8
  apply step h8; clear h8; intro UW zp5 h9
  apply step h9; clear h9; intro f4 hf4 h10
  apply step h10; clear h10; intro Iu zp7 h10b
  apply step h10b; clear h10b; intro f5 hf5 h11
  apply step h11; clear h11; intro UX zp6 h12
  apply step h12; clear h12; intro f6 hf6 h13
  apply step h13; clear h13; intro f7 hf7 h14
  simp only [Bool.and_eq_true] at h14
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1,hc2⟩,hc3⟩,hc4⟩,hc5⟩,hc6⟩,hc7⟩,hc24⟩,hc36⟩,hc45⟩:=h14
  exact ⟨m2,m3,m4,m5,m6,m7,f2,f3,UW,f4,Iu,f5,UX,f6,f7,
    hm2,hm3,hm4,hm5,hm6,hm7,hf2,hf3,zp5,hf4,zp7,hf5,zp6,hf6,hf7,
    hc1,hc2,hc3,hc4,hc5,hc6,hc7,hc24,hc36,hc45⟩
noncomputable def zmB (B:ℕ) (bin:ℕ → ℕ) (i:ℕ) :
    count 1 B bin 1 0 i ≤ B+1:=by
  have h1:count 1 B bin 1 0 i ≤ Fintype.card (zf B 1):=by
    rw [Pg]
    exact (Finset.sum_le_sum (g:=fun _ =>1) fun _ _ =>by split_ifs <;> decide).trans (by simp)
  have h2:Fintype.card (KM B) ≤ B+1:=(Fintype.card_subtype_le _).trans (by simp)
  have h3:Fintype.card (zf B 1) ≤ B+1:=by simpa [zf] using h2
  exact h1.trans h3
noncomputable def zdb {s c1 c2 c3 c4 c5 c6 c7:ℕ}
    (hs:0 < s) (hs4:s ≤ 4) (YW:s ∣ zw)
    (hc1:c1 < 2^28) (hc2:c2 < 2^28) (hc3:c3 < 2^28) (hc4:c4 < 2^28)
    (hc5:c5 < 2^28) (hc6:c6 < 2^28) (hc7:c7 < 2^28)
    (hok:F6 s c1 c2 c3 c4 c5 c6 c7 (word (2^80) (zo s 1) (count 1 B (zc s) 1 0)) = true) :
    (∀ i < zo s 1,count 1 B (zc s) 1 0 i ≤ c1) ∧
    (∀ i < zo s 2,count 1 B (zc s) 2 0 i ≤ c2) ∧
    (∀ i < zo s 3,count 1 B (zc s) 3 0 i ≤ c3) ∧
    (∀ i < zo s 4,count 1 B (zc s) 4 0 i ≤ c4) ∧
    (∀ i < zo s 5,count 1 B (zc s) 5 0 i ≤ c5) ∧
    (∀ i < zo s 6,count 1 B (zc s) 6 0 i ≤ c6) ∧
    (∀ i < zo s 7,count 1 B (zc s) 7 0 i ≤ c7) ∧
    (∀ i < zo s 4,count 1 B (zc s) 2 0 i ≤ 32767) ∧
    (∀ i < zo s 6,count 1 B (zc s) 3 0 i ≤ 1023) ∧
    (∀ i < zo s 5,count 1 B (zc s) 4 0 i ≤ 524287):=by
  have zaI:2^79 < 2^80:=Nat.pow_lt_pow_right (by decide) (by decide)
  have zoV:2^28 < 2^79:=Nat.pow_lt_pow_right (by decide) (by decide)
  have hcheck_lane:∀ L cap w f,cap < 2^28 → (∀ i < L,f i < 2^79) →
      w = word (2^80) L f → Jy L cap w = true → ∀ i < L,f i ≤ cap:=by
    intro L cap w f Vs hf hw hck
    unfold Jy at hck; simp only [bindN_eq,Zh,ZP] at hck
    have hcapW:zm 80 L*cap = word (2^80) L (fun _ =>cap):=by
      rw [QG 80 L (by decide),ZQ]; exact zT fun _ _ =>Nat.one_mul _
    have htopW:zm 80 L <<< 79 = zm 80 L*2^79:=by rw [Nat.shiftLeft_eq]
    rw [hw,hcapW,htopW] at hck
    exact KZ (w:=80) (by decide) hf (fun _ _ =>Vs.trans zoV) hck
  have U3:∀ k,1 ≤ k → k ≤ 7 → zo s k ≤ 1023593:=fun k hk1 hk7 =>by
    unfold zo; split_ifs
    · exact Nat.div_le_self _ _ |>.trans (by decide +kernel)
    · exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (by dsimp only [origin]; omega)
  have hconv_step:∀ (ka kb:ℕ) (fa fb:ℕ → ℕ) (La Lb Lc ca cb:ℕ),
      Lc ≤ La → Lc ≤ Lb → ca < 2^28 → cb < 2^28 →
      (∀ i < La,fa i = count 1 B (zc s) ka 0 i) →
      (∀ i < Lb,fb i = count 1 B (zc s) kb 0 i) →
      (∀ i < La,fa i ≤ ca) → (∀ i < Lb,fb i ≤ cb) →
      Lc ≤ 1023593 →
      Nat.land (Nat.mul (word (2^80) La fa) (word (2^80) Lb fb)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 Lc)) 1) =
        word (2^80) Lc (count 1 B (zc s) (ka+kb) 0):=by
    intro ka kb fa fb La Lb Lc ca cb hLa hLb hca_lt hcb_lt hfa hfb hca hcb zxg
    have YX:∀ k < Lc,
        (∑ i ∈ range (k+1),(if i < La then fa i else 0)*(if k - i < Lb then fb (k - i) else 0)) < 2^80:=by
      intro k hk
      calc ∑ i ∈ range (k+1),(if i < La then fa i else 0)*(if k - i < Lb then fb (k - i) else 0)
          ≤ ∑ _i ∈ range (k+1),ca*cb:=by
            apply Finset.sum_le_sum; intro i hi
            have hilt:=Finset.mem_range.mp hi
            rw [if_pos (by omega),if_pos (by omega)]; exact Nat.mul_le_mul (hca i (by omega)) (hcb (k - i) (by omega))
        _ = (k+1)*(ca*cb):=by simp
        _ < 2^80:=by
            have h1:k+1 ≤ 1023593:=by omega
            have h2:ca*cb < 2^28*2^28:=Nat.mul_lt_mul'' hca_lt hcb_lt
            exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
    rw [zei fa fb YX]
    refine zT fun k hk =>?_
    rw [zbq]
    refine Finset.sum_congr rfl fun i hi =>?_
    have hilt:=Finset.mem_range.mp hi
    rw [if_pos (by omega),if_pos (by omega),hfa i (by omega),hfb (k - i) (by omega)]
  have hconv_k2:(∀ i < zo s 1,count 1 B (zc s) 1 0 i ≤ c1) →
      Nat.land (Nat.mul (word (2^80) (zo s 1) (count 1 B (zc s) 1 0))
                        (word (2^80) (zo s 1) (count 1 B (zc s) 1 0)))
               (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 2))) 1) =
        word (2^80) (zo s 2) (count 1 B (zc s) 2 0):=by
    intro hb1
    have zxe:=U3 2 (by decide) (by decide)
    have YX:∀ k < zo s 2,
        (∑ i ∈ range (k+1),(if i < zo s 1 then count 1 B (zc s) 1 0 i else 0) *
                              (if k - i < zo s 1 then count 1 B (zc s) 1 0 (k - i) else 0)) < 2^80:=by
      intro k hk
      calc _ ≤ ∑ _i ∈ range (k+1),c1*c1:=by
            apply Finset.sum_le_sum; intro i _
            split_ifs with h1 h2
            · exact Nat.mul_le_mul (hb1 i h1) (hb1 (k - i) h2)
            · simp
            · simp
            · simp
        _ = (k+1)*(c1*c1):=by simp
        _ < 2^80:=by
            have h1:k+1 ≤ 1023593:=by omega
            have h2:c1*c1 < 2^28*2^28:=Nat.mul_lt_mul'' hc1 hc1
            exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
    rw [zei _ _ YX]
    refine zT fun k _ =>?_
    rw [show (2:ℕ) = 1+1 from rfl,zbq]
    refine Finset.sum_congr rfl fun i _ =>?_
    have h0:∀ m,(if m < zo s 1 then count 1 B (zc s) 1 0 m else 0) = count 1 B (zc s) 1 0 m:=fun m =>by
      split_ifs with h
      · rfl
      · unfold zo at h; simp only [↓reduceIte] at h
        exact (IU hs YW (by omega)).symm
    rw [h0 i,h0 (k - i)]
  have hconv_k3:(∀ i < zo s 1,count 1 B (zc s) 1 0 i ≤ c1) →
      (∀ i < zo s 3,count 1 B (zc s) 2 0 i ≤ c2) →
      Nat.land (Nat.mul (word (2^80) (zo s 1) (count 1 B (zc s) 1 0))
                        (word (2^80) (zo s 3) (count 1 B (zc s) 2 0)))
               (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 (zo s 3))) 1) =
        word (2^80) (zo s 3) (count 1 B (zc s) 3 0):=by
    intro hb1 hb2
    have zxf:=U3 3 (by decide) (by decide)
    have YX:∀ k < zo s 3,
        (∑ i ∈ range (k+1),(if i < zo s 1 then count 1 B (zc s) 1 0 i else 0) *
                              (if k - i < zo s 3 then count 1 B (zc s) 2 0 (k - i) else 0)) < 2^80:=by
      intro k hk
      calc _ ≤ ∑ _i ∈ range (k+1),c1*c2:=by
            apply Finset.sum_le_sum; intro i hi
            have hilt:=Finset.mem_range.mp hi
            rw [if_pos (by omega:k - i < zo s 3)]
            split_ifs with h1
            · exact Nat.mul_le_mul (hb1 i h1) (hb2 (k - i) (by omega))
            · simp
        _ = (k+1)*(c1*c2):=by simp
        _ < 2^80:=by
            have h1:k+1 ≤ 1023593:=by omega
            have h2:c1*c2 < 2^28*2^28:=Nat.mul_lt_mul'' hc1 hc2
            exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
    rw [zei _ _ YX]
    refine zT fun k hk =>?_
    rw [show (3:ℕ) = 1+2 from rfl,zbq]
    refine Finset.sum_congr rfl fun i hi =>?_
    have hilt:=Finset.mem_range.mp hi
    rw [if_pos (by omega:k - i < zo s 3)]
    have h0:(if i < zo s 1 then count 1 B (zc s) 1 0 i else 0) = count 1 B (zc s) 1 0 i:=by
      split_ifs with h
      · rfl
      · unfold zo at h; simp only [↓reduceIte] at h
        exact (IU hs YW (by omega)).symm
    rw [h0]
  have Eu:∀ (L1 L2:ℕ) (f:ℕ → ℕ),L2 ≤ L1 → (∀ i < L1,f i < 2^80) →
      Nat.land (word (2^80) L1 f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 L2)) 1) = word (2^80) L2 f:=by
    intro L1 L2 f hle hf
    rw [Qy,ZN,ZP,Zh,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
    rw [show L1 = L2+(L1 - L2) by omega,Words.split (2^80) L2 (L1 - L2),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (QD (2^80) L2 f (Nat.two_pow_pos 80) (fun i hi =>hf i (by omega)))]
  obtain ⟨m2,m3,m4,m5,m6,m7,f2,f3,UW,f4,Iu,f5,UX,f6,f7,
    hm2,hm3,hm4,hm5,hm6,hm7,hf2_d,hf3_d,hf2_4_d,hf4_d,hf4_5_d,hf5_d,hf3_6_d,hf6_d,hf7_d,
    hc1_ok,hc2_ok,hc3_ok,hc4_ok,hc5_ok,hc6_ok,hc7_ok,hc24_ok,hc36_ok,hc45_ok⟩:=zmz hok
  have zfk:∀ i < zo s 1,count 1 B (zc s) 1 0 i < 2^79:=fun i _ =>
    (zmB B (zc s) i).trans_lt (by decide +kernel)
  have hb1:∀ i < zo s 1,count 1 B (zc s) 1 0 i ≤ c1:=hcheck_lane _ _ _ _ hc1 zfk rfl hc1_ok
  have hf2_eq:f2 = word (2^80) (zo s 2) (count 1 B (zc s) 2 0):=by
    rw [hf2_d,hm2]; exact hconv_k2 hb1
  have zfl:∀ i < zo s 2,count 1 B (zc s) 2 0 i < 2^79:=fun i hi =>by
    rw [show (2:ℕ) = 1+1 from rfl,zbq]
    have hL2:=U3 2 (by decide) (by decide)
    calc _ ≤ ∑ _j ∈ range (i+1),c1*c1:=by
          apply Finset.sum_le_sum; intro j _
          have h1:∀ m,count 1 B (zc s) 1 0 m ≤ c1:=fun m =>by
            by_cases hm:m < zo s 1
            · exact hb1 m hm
            · unfold zo at hm; simp only [↓reduceIte] at hm
              rw [IU hs YW (by omega)]; exact Nat.zero_le _
          exact Nat.mul_le_mul (h1 j) (h1 (i - j))
      _ = (i+1)*(c1*c1):=by simp
      _ < 2^79:=by
          have h1:i+1 ≤ 1023593:=by omega
          have h2:c1*c1 < 2^28*2^28:=Nat.mul_lt_mul'' hc1 hc1
          exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
  have hb2:∀ i < zo s 2,count 1 B (zc s) 2 0 i ≤ c2:=hcheck_lane _ _ _ _ hc2 zfl hf2_eq hc2_ok
  have ze7:zo s 3 ≤ zo s 2:=by unfold zo; simp only [OfNat.ofNat_ne_one,↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have zaJ:zo s 4 ≤ zo s 2:=by unfold zo; simp only [OfNat.ofNat_ne_one,↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have ze8:zo s 5 ≤ zo s 1:=by
    unfold zo; simp only [↓reduceIte,OfNat.ofNat_ne_one]
    have:1361472 - 5*origin+s ≤ zw:=by dsimp only [origin,zw]; omega
    rw [← Nat.add_div_right _ hs]; exact Nat.div_le_div_right this
  have zdy:zo s 5 ≤ zo s 4:=by unfold zo; simp only [OfNat.ofNat_ne_one,↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have zaK:zo s 6 ≤ zo s 3:=by unfold zo; simp only [OfNat.ofNat_ne_one,↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have ze9:zo s 7 ≤ zo s 1:=by
    unfold zo; simp only [↓reduceIte,OfNat.ofNat_ne_one]
    have:1361472 - 7*origin+s ≤ zw:=by dsimp only [origin,zw]; omega
    rw [← Nat.add_div_right _ hs]; exact Nat.div_le_div_right this
  have zfa:zo s 7 ≤ zo s 6:=by unfold zo; simp only [OfNat.ofNat_ne_one,↓reduceIte]; exact Nat.add_le_add_right (Nat.div_le_div_right (by dsimp only [origin]; omega)) 1
  have ziT:∀ i < zo s 2,count 1 B (zc s) 2 0 i < 2^80:=fun i hi =>(zfl i hi).trans zaI
  have hf2_tr3:=Eu _ _ _ ze7 ziT
  have hf3_eq:f3 = word (2^80) (zo s 3) (count 1 B (zc s) 3 0):=by
    rw [hf3_d,hf2_eq,hm3,hf2_tr3]
    exact hconv_k3 hb1 (fun i hi =>hb2 i (hi.trans_le ze7))
  have hconv_79:∀ ka kb Lc ca cb,Lc ≤ 1023593 → ca < 2^28 → cb < 2^28 →
      (∀ i < Lc,count 1 B (zc s) ka 0 i ≤ ca) →
      (∀ i < Lc,count 1 B (zc s) kb 0 i ≤ cb) → ∀ i < Lc,count 1 B (zc s) (ka+kb) 0 i < 2^79:=by
    intro ka kb Lc ca cb hLc hca_lt hcb_lt ha hb i hi
    rw [zbq]
    calc _ ≤ ∑ _j ∈ range (i+1),ca*cb :=
          Finset.sum_le_sum fun j hj =>Nat.mul_le_mul (ha j (by have:=Finset.mem_range.mp hj; omega)) (hb (i - j) (by omega))
      _ = (i+1)*(ca*cb):=by simp
      _ < 2^79:=by
          have h1:i+1 ≤ 1023593:=by omega
          have h2:ca*cb < 2^28*2^28:=Nat.mul_lt_mul'' hca_lt hcb_lt
          exact (Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)).trans_le (by decide +kernel)
  have zfm:∀ i < zo s 3,count 1 B (zc s) 3 0 i < 2^79 :=
    hconv_79 1 2 _ c1 c2 (U3 3 (by decide) (by decide)) hc1 hc2
      (fun i hi =>by by_cases h:i < zo s 1; exact hb1 i h; unfold zo at h; simp at h; rw [IU hs YW (by omega)]; exact Nat.zero_le _)
      (fun i hi =>hb2 i (hi.trans_le ze7))
  have hb3:∀ i < zo s 3,count 1 B (zc s) 3 0 i ≤ c3:=hcheck_lane _ _ _ _ hc3 zfm hf3_eq hc3_ok
  have hf2_tr4:=Eu _ _ _ zaJ ziT
  have hf4_eq:f4 = word (2^80) (zo s 4) (count 1 B (zc s) 4 0):=by
    rw [hf4_d,hf2_4_d,hf2_eq,hm4,hf2_tr4]
    exact hconv_step 2 2 _ _ _ _ _ c2 c2 le_rfl le_rfl hc2 hc2 (fun _ _ =>rfl) (fun _ _ =>rfl)
      (fun i hi =>hb2 i (hi.trans_le zaJ)) (fun i hi =>hb2 i (hi.trans_le zaJ)) (U3 4 (by decide) (by decide))
  have zfn:∀ i < zo s 4,count 1 B (zc s) 4 0 i < 2^79 :=
    hconv_79 2 2 _ c2 c2 (U3 4 (by decide) (by decide)) hc2 hc2
      (fun i hi =>hb2 i (hi.trans_le zaJ)) (fun i hi =>hb2 i (hi.trans_le zaJ))
  have hb4:∀ i < zo s 4,count 1 B (zc s) 4 0 i ≤ c4:=hcheck_lane _ _ _ _ hc4 zfn hf4_eq hc4_ok
  have hf1_tr5:=Eu _ _ _ ze8 (fun i hi =>(zfk i hi).trans zaI)
  have hf4_tr5:=Eu _ _ _ zdy (fun i hi =>(zfn i hi).trans zaI)
  have hf5_eq:f5 = word (2^80) (zo s 5) (count 1 B (zc s) 5 0):=by
    rw [hf5_d,hf4_5_d,hf4_eq,hm5,hf1_tr5,hf4_tr5]
    exact hconv_step 1 4 _ _ _ _ _ c1 c4 le_rfl le_rfl hc1 hc4 (fun _ _ =>rfl) (fun _ _ =>rfl)
      (fun i hi =>hb1 i (hi.trans_le ze8)) (fun i hi =>hb4 i (hi.trans_le zdy)) (U3 5 (by decide) (by decide))
  have zp9:∀ i < zo s 5,count 1 B (zc s) 5 0 i < 2^79 :=
    hconv_79 1 4 _ c1 c4 (U3 5 (by decide) (by decide)) hc1 hc4
      (fun i hi =>hb1 i (hi.trans_le ze8)) (fun i hi =>hb4 i (hi.trans_le zdy))
  have hb5:∀ i < zo s 5,count 1 B (zc s) 5 0 i ≤ c5:=hcheck_lane _ _ _ _ hc5 zp9 hf5_eq hc5_ok
  have hf3_tr6:=Eu _ _ _ zaK (fun i hi =>(zfm i hi).trans zaI)
  have hf6_eq:f6 = word (2^80) (zo s 6) (count 1 B (zc s) 6 0):=by
    rw [hf6_d,hf3_6_d,hf3_eq,hm6,hf3_tr6]
    exact hconv_step 3 3 _ _ _ _ _ c3 c3 le_rfl le_rfl hc3 hc3 (fun _ _ =>rfl) (fun _ _ =>rfl)
      (fun i hi =>hb3 i (hi.trans_le zaK)) (fun i hi =>hb3 i (hi.trans_le zaK)) (U3 6 (by decide) (by decide))
  have ziU:∀ i < zo s 6,count 1 B (zc s) 6 0 i < 2^79 :=
    hconv_79 3 3 _ c3 c3 (U3 6 (by decide) (by decide)) hc3 hc3
      (fun i hi =>hb3 i (hi.trans_le zaK)) (fun i hi =>hb3 i (hi.trans_le zaK))
  have hb6:∀ i < zo s 6,count 1 B (zc s) 6 0 i ≤ c6:=hcheck_lane _ _ _ _ hc6 ziU hf6_eq hc6_ok
  have hf1_tr7:=Eu _ _ _ ze9 (fun i hi =>(zfk i hi).trans zaI)
  have hf6_tr7:=Eu _ _ _ zfa (fun i hi =>(ziU i hi).trans zaI)
  have hf7_eq:f7 = word (2^80) (zo s 7) (count 1 B (zc s) 7 0):=by
    rw [hf7_d,hf6_eq,hm7,hf1_tr7,hf6_tr7]
    exact hconv_step 1 6 _ _ _ _ _ c1 c6 le_rfl le_rfl hc1 hc6 (fun _ _ =>rfl) (fun _ _ =>rfl)
      (fun i hi =>hb1 i (hi.trans_le ze9)) (fun i hi =>hb6 i (hi.trans_le zfa)) (U3 7 (by decide) (by decide))
  have zqa:∀ i < zo s 7,count 1 B (zc s) 7 0 i < 2^79 :=
    hconv_79 1 6 _ c1 c6 (U3 7 (by decide) (by decide)) hc1 hc6
      (fun i hi =>hb1 i (hi.trans_le ze9)) (fun i hi =>hb6 i (hi.trans_le zfa))
  have hb7:∀ i < zo s 7,count 1 B (zc s) 7 0 i ≤ c7:=hcheck_lane _ _ _ _ hc7 zqa hf7_eq hc7_ok
  have hf2_4_eq:UW = word (2^80) (zo s 4) (count 1 B (zc s) 2 0):=by
    rw [hf2_4_d,hf2_eq,hm4,hf2_tr4]
  have hf3_6_eq:UX = word (2^80) (zo s 6) (count 1 B (zc s) 3 0):=by
    rw [hf3_6_d,hf3_eq,hm6,hf3_tr6]
  have hf4_5_eq:Iu = word (2^80) (zo s 5) (count 1 B (zc s) 4 0):=by
    rw [hf4_5_d,hf4_eq,hm5,hf4_tr5]
  have zpY:∀ i < zo s 4,count 1 B (zc s) 2 0 i ≤ 32767 :=
    hcheck_lane _ _ _ _ (by decide) (fun i hi =>zfl i (hi.trans_le zaJ)) hf2_4_eq hc24_ok
  have zpZ:∀ i < zo s 6,count 1 B (zc s) 3 0 i ≤ 1023 :=
    hcheck_lane _ _ _ _ (by decide) (fun i hi =>zfm i (hi.trans_le zaK)) hf3_6_eq hc36_ok
  have zp0:∀ i < zo s 5,count 1 B (zc s) 4 0 i ≤ 524287 :=
    hcheck_lane _ _ _ _ (by decide) (fun i hi =>zfn i (hi.trans_le zdy)) hf4_5_eq hc45_ok
  exact ⟨hb1,hb2,hb3,hb4,hb5,hb6,hb7,zpY,zpZ,zp0⟩
noncomputable def UM (i:ℕ) (hi:i < zo 1 1) :
    count 1 B (zc 1) 1 0 i < 3072:=by
  have hq:ScanData.EffMod 21:=by unfold ScanData.EffMod; decide
  have ZM:=zf6 (q:=21) (B:=B) (by decide) (by decide +kernel) (zc 1) i
  rw [← ZM]
  have hcard:((range 21).filter (·.Coprime 21)).card = 12:=by decide
  calc ∑ a ∈ (range 21).filter (·.Coprime 21),count 21 B (zc 1) 1 a i
      ≤ ∑ _a ∈ (range 21).filter (·.Coprime 21),255:=by
        apply Finset.sum_le_sum; intro a ha
        have halt:=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hlt:=Pf hq halt (by simpa [zo,scaleOf] using hi)
        simp only [scaleOf] at hlt; omega
    _ = 12*255:=by rw [Finset.sum_const,hcard]; rfl
    _ < 3072:=by decide
noncomputable def zta (i:ℕ) (hi:i < zo 3 1) :
    count 1 B (zc 3) 1 0 i < 16384:=by
  have hq:ScanData.EffMod 49:=by unfold ScanData.EffMod; decide
  have ZM:=zf6 (q:=49) (B:=B) (by decide) (by decide +kernel) (zc 3) i
  rw [← ZM]
  have hcard:((range 49).filter (·.Coprime 49)).card = 42:=by decide
  calc ∑ a ∈ (range 49).filter (·.Coprime 49),count 49 B (zc 3) 1 a i
      ≤ ∑ _a ∈ (range 49).filter (·.Coprime 49),255:=by
        apply Finset.sum_le_sum; intro a ha
        have halt:=Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hlt:=Pf hq halt (by simpa [zo,scaleOf] using hi)
        simp only [scaleOf] at hlt; omega
    _ = 42*255:=by rw [Finset.sum_const,hcard]; rfl
    _ < 16384:=by decide
noncomputable def zd5 {s:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) :
    (∀ k,1 ≤ k → k ≤ 7 → ∀ i < zo s k,count 1 B (zc s) k 0 i ≤ Y2 s k) ∧
    (∀ i < zo s 4,count 1 B (zc s) 2 0 i ≤ 32767) ∧
    (∀ i < zo s 6,count 1 B (zc s) 3 0 i ≤ 1023) ∧
    (∀ i < zo s 5,count 1 B (zc s) 4 0 i ≤ 524287):=by
  have zu:∀ {x:ℕ} {g:ℕ → Bool} {Q:Prop},
      zb x g = true → (∀ y,y = x → g y = true → Q) → Q:=by
    intro x g Q h cont; rw [bindN_eq] at h; exact cont x rfl h
  have Vo:∀ {x:List ℕ} {g:List ℕ → Bool} {Q:Prop},
      zd x g = true → (∀ y,y = x → g y = true → Q) → Q:=by
    intro x g Q h cont; rw [zbk] at h; exact cont x rfl h
  have zfq:Ij (Q8 20 8 16) 21 (JV 21) 0 =
      word (2^16) (zo 1 1) (count 1 B (zc 1) 1 0) :=
    zk9 (by unfold ScanData.EffMod; decide) (by decide +kernel) (by decide +kernel)
  have ziW:Ea (Vn 19 32 16) (Yj 19 32 16)
      (word (2^16) (zo 1 1) (count 1 B (zc 1) 1 0)) =
      word (2^16) (zo 2 1) (count 1 B (zc 2) 1 0):=by
    have h2L:zo 1 1 = 2*zo 2 1:=by decide
    rw [h2L]
    have hf:=zgY (d:=19) (L:=zo 2 1) (by decide +kernel) (count 1 B (zc 1) 1 0)
      (fun j hj =>by
        have h1:=UM (2*j) (by rw [h2L]; omega)
        have h2:=UM (2*j+1) (by rw [h2L]; omega)
        omega)
      (fun j hj =>IU (s:=1) (by decide) (by decide) (by simp only [zo,zw,↓reduceIte] at *; omega))
    exact hf.trans (zT fun j _ =>(Fz (s:=1)).symm)
  have zqo:Ea (Vn 18 32 16) (Yj 18 32 16)
      (word (2^16) (zo 2 1) (count 1 B (zc 2) 1 0)) =
      word (2^16) (zo 4 1) (count 1 B (zc 4) 1 0):=by
    have h2L:zo 2 1 = 2*zo 4 1:=by decide
    have h2L1:zo 1 1 = 2*zo 2 1:=by decide
    rw [h2L]
    have hf:=zgY (d:=18) (L:=zo 4 1) (by decide +kernel) (count 1 B (zc 2) 1 0)
      (fun j hj =>by
        rw [show (2:ℕ) = 2*1 from rfl,Fz,Fz]
        simp only [Nat.mul_one]
        have h1:=UM (2*(2*j)) (by rw [h2L1,h2L]; omega)
        have h2:=UM (2*(2*j)+1) (by rw [h2L1,h2L]; omega)
        have h3:=UM (2*(2*j+1)) (by rw [h2L1,h2L]; omega)
        have h4:=UM (2*(2*j+1)+1) (by rw [h2L1,h2L]; omega)
        omega)
      (fun j hj =>IU (s:=2) (by decide) (by decide) (by simp only [zo,zw,↓reduceIte] at *; omega))
    exact hf.trans (zT fun j _ =>(Fz (s:=2)).symm)
  have zqn:Ij (Q8 18 8 16) 49 (JV 49) 0 =
      word (2^16) (zo 3 1) (count 1 B (zc 3) 1 0) :=
    zk9 (by unfold ScanData.EffMod; decide) (by decide +kernel) (by decide +kernel)
  have hexp16:∀ d L f,L ≤ 2^d → (∀ j < L,f j < 2^16) →
      VI 16 80 (Q8 d 16 80) (word (2^16) L f) = word (2^80) L f:=by
    intro d L f hL hf
    rw [Z9 hL,zeF d 16 80 (by decide) (by decide) _ (fun j _ =>by
      split_ifs with h; exact hf j h; exact Nat.two_pow_pos 16),← Z9 hL]
  interval_cases s
  · have hok:=ztb; unfold zc8 at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro s16 hs16 hok
    apply Vo hok; intro ms16 hms16 hok; apply zu hok; intro s80 hs80 hok
    have hs80_eq:s80 = word (2^80) (zo 1 1) (count 1 B (zc 1) 1 0):=by
      rw [hs80,hms16,hs16,hms8,zfq]
      exact hexp16 20 _ _ (by decide +kernel) (fun j hj =>(UM j hj).trans (by decide))
    rw [hs80_eq] at hok
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b24,b36,b45⟩:=zdb (s:=1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi =>by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi],b24,b36,b45⟩
  · have hok:=ztc; unfold zc9 at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro zxk hs1d hok
    apply Vo hok; intro sh19 hsh19 hok; apply zu hok; intro ev19 hev19 hok
    apply zu hok; intro zxl hs2d hok; apply Vo hok; intro ms16 hms16 hok
    apply zu hok; intro s80 hs80 hok
    have hs80_eq:s80 = word (2^80) (zo 2 1) (count 1 B (zc 2) 1 0):=by
      rw [hs80,hms16,hs2d,hsh19,hev19,hs1d,hms8,zfq,ziW]
      have h2L:zo 1 1 = 2*zo 2 1:=by decide
      exact hexp16 19 _ _ (by decide +kernel) (fun j hj =>by
        rw [show (2:ℕ) = 2*1 from rfl,Fz]
        have h1:=UM (2*j) (by rw [h2L]; omega)
        have h2:=UM (2*j+1) (by rw [h2L]; omega)
        omega)
    rw [hs80_eq] at hok
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b24,b36,b45⟩:=zdb (s:=2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi =>by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi],b24,b36,b45⟩
  · have hok:=ztd; unfold zda at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro s3d hs3d hok
    apply Vo hok; intro ms16 hms16 hok; apply zu hok; intro s80 hs80 hok
    have hs80_eq:s80 = word (2^80) (zo 3 1) (count 1 B (zc 3) 1 0):=by
      rw [hs80,hms16,hs3d,hms8,zqn]
      exact hexp16 18 _ _ (by decide +kernel) (fun j hj =>(zta j hj).trans (by decide))
    rw [hs80_eq] at hok
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b24,b36,b45⟩:=zdb (s:=3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi =>by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi],b24,b36,b45⟩
  · have hok:=zte; unfold zev at hok
    apply Vo hok; intro ms8 hms8 hok; apply zu hok; intro s1d hs1d hok
    apply Vo hok; intro sh19 hsh19 hok; apply zu hok; intro ev19 hev19 hok
    apply zu hok; intro s2d hs2d hok; apply Vo hok; intro sh18 hsh18 hok
    apply zu hok; intro ev18 hev18 hok; apply zu hok; intro s4d hs4d hok
    apply Vo hok; intro ms16 hms16 hok; apply zu hok; intro s80 hs80 hok
    have hs80_eq:s80 = word (2^80) (zo 4 1) (count 1 B (zc 4) 1 0):=by
      rw [hs80,hms16,hs4d,hsh18,hev18,hs2d,hsh19,hev19,hs1d,hms8,zfq,ziW,zqo]
      have h2L:zo 2 1 = 2*zo 4 1:=by decide
      have h2L1:zo 1 1 = 2*zo 2 1:=by decide
      exact hexp16 18 _ _ (by decide +kernel) (fun j hj =>by
        rw [show (4:ℕ) = 2*2 from rfl,Fz,
          show (2:ℕ) = 2*1 from rfl,Fz,Fz]
        simp only [Nat.mul_one]
        have h1:=UM (2*(2*j)) (by rw [h2L1,h2L]; omega)
        have h2:=UM (2*(2*j)+1) (by rw [h2L1,h2L]; omega)
        have h3:=UM (2*(2*j+1)) (by rw [h2L1,h2L]; omega)
        have h4:=UM (2*(2*j+1)+1) (by rw [h2L1,h2L]; omega)
        omega)
    rw [hs80_eq] at hok
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b24,b36,b45⟩:=zdb (s:=4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hok
    exact ⟨fun k hk1 hk7 i hi =>by interval_cases k <;> [exact b1 i hi; exact b2 i hi; exact b3 i hi; exact b4 i hi; exact b5 i hi; exact b6 i hi; exact b7 i hi],b24,b36,b45⟩
noncomputable def FY {s k i:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (hk1:1 ≤ k) (hk7:k ≤ 7)
    (hi:i < zo s k):count 1 B (zc s) k 0 i ≤ Y2 s k :=
  (zd5 hs1 hs4).1 k hk1 hk7 i hi
noncomputable def ztf {s i:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (hi:i < zo s 4) :
    count 1 B (zc s) 2 0 i ≤ 32767 :=
  (zd5 hs1 hs4).2.1 i hi
noncomputable def ztg {s i:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (hi:i < zo s 6) :
    count 1 B (zc s) 3 0 i ≤ 1023 :=
  (zd5 hs1 hs4).2.2.1 i hi
noncomputable def zth {s i:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (hi:i < zo s 5) :
    count 1 B (zc s) 4 0 i ≤ 524287 :=
  (zd5 hs1 hs4).2.2.2 i hi
end ScalarGuard
end

end B6f45

end
