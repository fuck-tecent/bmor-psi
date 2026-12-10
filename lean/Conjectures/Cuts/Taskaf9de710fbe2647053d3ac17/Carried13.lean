import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried12
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried05b

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace GridCheck
open Finset Words ShiftPack AtomTuples BinTransfer CoarseShort Center Grid NodeBase ReqVecs BaseSieve BitCore ScalarGuard OuterKronecker Edges LogShort RegTable

abbrev ZI:ℕ:=1180591620717411303423
abbrev zcM:ℕ:=281474976710655
abbrev zcN:ℕ:=79228162514263774643590529025
abbrev zW:ℕ:=302231454903657293676543
abbrev zX:ℕ:=91343852333181432387729697581857881413908430849
abbrev V0:ℕ:=2417851639229258349412351
abbrev V1:ℕ:=5846006549323611672814734495161853620107031347201
abbrev Je:ℕ:=590295810358705651711
abbrev Ql:ℕ:=8589934592
abbrev VG:ℕ:=17179869184
abbrev Vb:ℕ:=34359738368
abbrev Ke:ℕ:=34359738368
noncomputable def zq {k:ℕ} (c:ℕ) (idx:zf B k → ℕ) (t:zf B k):ℕ:=c*idx t
abbrev Yb (s k:ℕ):zf B k → ℕ:=index (zc s)
noncomputable def FN {s c sl k:ℕ} {idx:zf B k → ℕ}
    (h:zH s c sl idx):zH s 1 sl (zq c idx):=fun t =>by
  simpa only [zq,Nat.one_mul] using h t
noncomputable def KA {q c k:ℕ} (hc:1 ≤ c) (idx:zf B k → ℕ) (a i:ℕ) :
    zi q B (zq c idx) a i = if i % c = 0 then zi q B idx a (i/c) else 0:=by
  unfold zi zq
  split_ifs with Ye
  · refine Finset.sum_congr rfl fun t _ =>?_
    have hiff:c*idx t = i ↔ idx t = i/c :=
      ⟨fun h =>by rw [← h,Nat.mul_div_cancel_left _ (by omega)],
       fun h =>by rw [h,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero Ye)]⟩
    simp only [hiff]
  · apply Finset.sum_eq_zero; intro t _
    rw [if_neg]; intro h; exact Ye (by rw [← h.1,Nat.mul_mod_right])
noncomputable def zlT (q k c:ℕ) (f:zf B k → ℕ) (S:Finset ℕ) (w:ℕ → ℕ) :
    ∑ i ∈ S,w i*zi q B f c i =
      ∑ t:zf B k,if f t ∈ S ∧ YQ t % q = c % q then w (f t) else 0:=by
  classical
  simp_rw [zi,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ =>?_
  by_cases hp:YQ t % q = c % q
  · by_cases hm:f t ∈ S
    · rw [if_pos ⟨hm,hp⟩,Finset.sum_eq_single (f t)]
      · rw [if_pos ⟨rfl,hp⟩]
      · intro i _ hne; rw [if_neg (fun h =>hne h.1.symm)]
      · intro h; exact absurd hm h
    · rw [if_neg (fun h =>hm h.1)]; apply Finset.sum_eq_zero; intro i hi; rw [if_neg (fun ⟨heq,_⟩ =>hm (heq ▸ hi))]
  · rw [if_neg (fun h =>hp h.2)]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (fun h =>hp h.2)]
noncomputable def JR (s q k w:ℕ) (f:zf B k → ℕ) (c j:ℕ):ℕ :=
  ∑ i ∈ (if k*origin+w*s ≤ j then range ((j - (k*origin+w*s))/s+1) else ∅),
    (k*origin+s*i)*zi q B f c i
noncomputable def JN (s q k w:ℕ) (f:zf B k → ℕ) (c j:ℕ):ℕ :=
  ∑ i ∈ (if k*origin ≤ j then range ((j - k*origin)/s+1) else ∅),
    (k*origin+w*s+s*i)*zi q B f c i
noncomputable def zdK (s q k w:ℕ) (f:zf B k → ℕ) (c j:ℕ) :
    JR s q k w f c j ≤ JN s q k w f c j:=by
  unfold JR JN
  split_ifs with h1 h2
  · have Qm:range ((j - (k*origin+w*s))/s+1) ⊆ range ((j - k*origin)/s+1):=by
      intro i hi; rw [Finset.mem_range] at hi ⊢
      have hd:=Nat.div_le_div_right (c:=s) (Nat.sub_le_sub_left (Nat.le_add_right (k*origin) (w*s)) j)
      exact lt_of_lt_of_le hi (Nat.add_le_add_right hd 1)
    refine (Finset.sum_le_sum_of_subset_of_nonneg Qm (fun _ _ _ =>Nat.zero_le _)).trans ?_
    apply Finset.sum_le_sum; intro i _
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · exfalso; exact h2 (le_trans (Nat.le_add_right _ _) h1)
  · exact Nat.zero_le _
  · simp only [Finset.sum_empty]; exact le_rfl
noncomputable def zs1 {s q k sl w c x j:ℕ} {f:zf B k → ℕ}
    (hs:0 < s) (hB:1 ≤ B) (hx:0 < x)
    (hb:zH s 1 sl f) (hw:w = k+sl)
    (jl:(j:ℝ)/49152 ≤ Real.log (x:ℝ)) (jh:Real.log (x:ℝ) < ((j:ℝ)+1)/49152) :
    let mass:=∑ n ∈ (range (x+1)).filter (fun n =>n % q = c % q),
      Real.log (n:ℝ)*(K9 B^k) n
    (JR s q k w f c j:ℝ)/49152 ≤ mass ∧ mass ≤ (JN s q k w f c j:ℝ)/49152:=by
  classical
  subst hw
  dsimp only
  rw [zlV q B k x c hB,JR,JN,
    zlT,zlT]
  have tuple_f_log (t:zf B k) :
      ((k*origin+s*f t:ℕ):ℝ)/49152 ≤ Real.log (YQ t:ℝ) ∧
      Real.log (YQ t:ℝ) ≤ ((k*origin+(k+sl)*s+s*f t:ℕ):ℝ)/49152:=by
    have hh:=zee hs t
    obtain ⟨h1,h2⟩:=hb t
    rw [Nat.one_mul] at h1 h2
    have hloN:k*origin+s*f t ≤ k*origin+s*index (zc s) t :=
      Nat.add_le_add_left (Nat.mul_le_mul_left s h1) _
    have hhiN:k*(origin+s)+s*index (zc s) t ≤ k*origin+(k+sl)*s+s*f t:=by
      have:s*index (zc s) t ≤ s*(f t+sl):=Nat.mul_le_mul_left s h2
      nlinarith
    have hloR:((k*origin+s*f t:ℕ):ℝ) ≤ ((k*origin+s*index (zc s) t:ℕ):ℝ):=by exact_mod_cast hloN
    have hhiR:((k*(origin+s)+s*index (zc s) t:ℕ):ℝ) ≤ ((k*origin+(k+sl)*s+s*f t:ℕ):ℝ):=by exact_mod_cast hhiN
    exact ⟨by linarith only [hh.1,hloR],by linarith only [hh.2,hhiR]⟩
  have transfer (t:zf B k) :
      (k*origin+(k+sl)*s+s*f t ≤ j → YQ t ≤ x) ∧
      (YQ t ≤ x → k*origin+s*f t ≤ j):=by
    have hh:=tuple_f_log t
    have hp:(0:ℝ) < YQ t:=by exact_mod_cast zd3 t
    have hx':(0:ℝ) < x:=by exact_mod_cast hx
    constructor
    · intro H
      have hr:((k*origin+(k+sl)*s+s*f t:ℕ):ℝ) ≤ j:=by exact_mod_cast H
      have HL:Real.log (YQ t:ℝ) ≤ Real.log (x:ℝ):=by linarith only [hh.2,hr,jl]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL:=Real.log_le_log hp (show (YQ t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr:(j:ℝ)+1 ≤ ((k*origin+s*f t:ℕ):ℝ):=by
        exact_mod_cast (show j+1 ≤ k*origin+s*f t by omega)
      linarith only [hh.1,HL,jh,hr]
  have hmem_lo (i:ℕ) :
      i ∈ (if k*origin+(k+sl)*s ≤ j then range ((j - (k*origin+(k+sl)*s))/s+1) else ∅) ↔
      k*origin+(k+sl)*s+s*i ≤ j:=by
    split_ifs with h
    · simp only [mem_range,Nat.lt_succ_iff]
      rw [Nat.le_div_iff_mul_le hs,Nat.mul_comm i s]; omega
    · simp only [notMem_empty,false_iff]
      intro hle; exact h (le_trans (Nat.le_add_right _ _) hle)
  have hmem_hi (i:ℕ) :
      i ∈ (if k*origin ≤ j then range ((j - k*origin)/s+1) else ∅) ↔
      k*origin+s*i ≤ j:=by
    split_ifs with h
    · simp only [mem_range,Nat.lt_succ_iff]
      rw [Nat.le_div_iff_mul_le hs,Nat.mul_comm i s]; omega
    · simp only [notMem_empty,false_iff]
      intro hle; exact h (le_trans (Nat.le_add_right _ _) hle)
  constructor
  · rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum; intro t _
    simp only [hmem_lo]
    by_cases H:k*origin+(k+sl)*s+s*f t ≤ j ∧ YQ t % q = c % q
    · rw [if_pos H,if_pos ⟨(transfer t).1 H.1,H.2⟩]
      exact (tuple_f_log t).1
    · rw [if_neg H,Nat.cast_zero,zero_div]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast zd3 t)
      · exact le_rfl
  · rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum; intro t _
    simp only [hmem_hi]
    by_cases H:YQ t ≤ x ∧ YQ t % q = c % q
    · rw [if_pos H,if_pos ⟨(transfer t).2 H.1,H.2⟩]
      exact (tuple_f_log t).2
    · rw [if_neg H]
      split_ifs
      · positivity
      · simp
noncomputable def FX (s q k w:ℕ) (f:zf B k → ℕ) (c j:ℕ):Boxes.Box :=
  ⟨(JR s q k w f c j:ℤ),(JN s q k w f c j:ℤ)⟩
noncomputable def VX (s q w4 w5 w6 w7:ℕ)
    (f4:zf B 4 → ℕ) (f5:zf B 5 → ℕ) (f6:zf B 6 → ℕ) (f7:zf B 7 → ℕ)
    (c j:ℕ):Boxes.Box :=
  Boxes.sum (range 7) fun m =>
    Boxes.times (coeff m) (match m with
      | 0 =>EL s q B 1 c j
      | 1 =>EL s q B 2 c j
      | 2 =>EL s q B 3 c j
      | 3 =>FX s q 4 w4 f4 c j
      | 4 =>FX s q 5 w5 f5 c j
      | 5 =>FX s q 6 w6 f6 c j
      | _ =>FX s q 7 w7 f7 c j)
noncomputable def zk3 (s q w4 w5 w6 w7:ℕ)
    (f4:zf B 4 → ℕ) (f5:zf B 5 → ℕ) (f6:zf B 6 → ℕ) (f7:zf B 7 → ℕ)
    (c j:ℕ) :
    (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j).lo =
      (420*(Un s q B 1 c j:ℤ)+140*(Un s q B 3 c j:ℤ) +
        84*(JR s q 5 w5 f5 c j:ℤ)+60*(JR s q 7 w7 f7 c j:ℤ)) -
      (210*(Uf s q B 2 c j:ℤ)+105*(JN s q 4 w4 f4 c j:ℤ) +
        70*(JN s q 6 w6 f6 c j:ℤ)):=by
  simp only [VX,Boxes.sum,Finset.sum_range_succ,Finset.sum_range_zero,coeff,Boxes.times,EL,FX]
  simp only [show (0:ℤ) ≤ 420 by decide,show ¬ (0:ℤ) ≤ -210 by decide,
    show (0:ℤ) ≤ 140 by decide,show ¬ (0:ℤ) ≤ -105 by decide,
    show (0:ℤ) ≤ 84 by decide,show ¬ (0:ℤ) ≤ -70 by decide,
    show (0:ℤ) ≤ 60 by decide,↓reduceIte]
  ring
noncomputable def zk2 (s q w4 w5 w6 w7:ℕ)
    (f4:zf B 4 → ℕ) (f5:zf B 5 → ℕ) (f6:zf B 6 → ℕ) (f7:zf B 7 → ℕ)
    (c j:ℕ) :
    (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j).hi =
      (420*(Uf s q B 1 c j:ℤ)+140*(Uf s q B 3 c j:ℤ) +
        84*(JN s q 5 w5 f5 c j:ℤ)+60*(JN s q 7 w7 f7 c j:ℤ)) -
      (210*(Un s q B 2 c j:ℤ)+105*(JR s q 4 w4 f4 c j:ℤ) +
        70*(JR s q 6 w6 f6 c j:ℤ)):=by
  simp only [VX,Boxes.sum,Finset.sum_range_succ,Finset.sum_range_zero,coeff,Boxes.times,EL,FX]
  simp only [show (0:ℤ) ≤ 420 by decide,show ¬ (0:ℤ) ≤ -210 by decide,
    show (0:ℤ) ≤ 140 by decide,show ¬ (0:ℤ) ≤ -105 by decide,
    show (0:ℤ) ≤ 84 by decide,show ¬ (0:ℤ) ≤ -70 by decide,
    show (0:ℤ) ≤ 60 by decide,↓reduceIte]
  ring
noncomputable def zfv (s q B k c j:ℕ) :
    Un s q B k c j ≤ Uf s q B k c j:=by
  rw [zdL,zdD]
  split_ifs with h1 h2
  · have Qm:range ((j - k*(origin+s))/s+1) ⊆ range ((j - k*origin)/s+1):=by
      intro i hi; rw [Finset.mem_range] at hi ⊢
      have hd:=Nat.div_le_div_right (c:=s) (Nat.sub_le_sub_left (Nat.mul_le_mul_left k (Nat.le_add_right origin s)) j)
      exact lt_of_lt_of_le hi (Nat.add_le_add_right hd 1)
    refine (Finset.sum_le_sum_of_subset_of_nonneg Qm (fun _ _ _ =>Nat.zero_le _)).trans ?_
    apply Finset.sum_le_sum; intro i _
    have hle:k*origin ≤ k*(origin+s):=Nat.mul_le_mul_left k (Nat.le_add_right _ _)
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hle _)
  · exfalso; apply h2
    exact (Nat.mul_le_mul_left k (Nat.le_add_right _ _)).trans h1
  · exact Nat.zero_le _
  · simp only [Finset.sum_empty]; exact le_rfl
noncomputable def zk4 (s q w4 w5 w6 w7:ℕ)
    (f4:zf B 4 → ℕ) (f5:zf B 5 → ℕ) (f6:zf B 6 → ℕ) (f7:zf B 7 → ℕ)
    (c j:ℕ) :
    (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j).lo ≤
    (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j).hi:=by
  rw [zk3,zk2]
  have h1:(Un s q B 1 c j:ℤ) ≤ Uf s q B 1 c j:=by exact_mod_cast zfv s q B 1 c j
  have h2:(Un s q B 2 c j:ℤ) ≤ Uf s q B 2 c j:=by exact_mod_cast zfv s q B 2 c j
  have h3:(Un s q B 3 c j:ℤ) ≤ Uf s q B 3 c j:=by exact_mod_cast zfv s q B 3 c j
  have h4:(JR s q 4 w4 f4 c j:ℤ) ≤ JN s q 4 w4 f4 c j:=by exact_mod_cast zdK s q 4 w4 f4 c j
  have h5:(JR s q 5 w5 f5 c j:ℤ) ≤ JN s q 5 w5 f5 c j:=by exact_mod_cast zdK s q 5 w5 f5 c j
  have h6:(JR s q 6 w6 f6 c j:ℤ) ≤ JN s q 6 w6 f6 c j:=by exact_mod_cast zdK s q 6 w6 f6 c j
  have h7:(JR s q 7 w7 f7 c j:ℤ) ≤ JN s q 7 w7 f7 c j:=by exact_mod_cast zdK s q 7 w7 f7 c j
  linarith
noncomputable def ztT {s q w4 w5 w6 w7 c x j:ℕ}
    {f4:zf B 4 → ℕ} {f5:zf B 5 → ℕ} {f6:zf B 6 → ℕ} {f7:zf B 7 → ℕ}
    (hs:0 < s) (hB:1 ≤ B) (hx:0 < x)
    (hb4:zH s 1 (w4 - 4) f4) (hw4:4 ≤ w4)
    (hb5:zH s 1 (w5 - 5) f5) (hw5:5 ≤ w5)
    (hb6:zH s 1 (w6 - 6) f6) (hw6:6 ≤ w6)
    (hb7:zH s 1 (w7 - 7) f7) (hw7:7 ≤ w7)
    (jl:(j:ℝ)/49152 ≤ Real.log (x:ℝ)) (jh:Real.log (x:ℝ) < ((j:ℝ)+1)/49152) :
    Boxes.Contains (VX s q w4 w5 w6 w7 f4 f5 f6 f7 c j)
      ((420*49152:ℝ) * ∑ n ∈ (range (x+1)).filter (fun n =>n % q = c % q),WheelCert.short B n):=by
  let filt:=(range (x+1)).filter (fun n =>n % q = c % q)
  let v:=fun m:ℕ =>∑ n ∈ filt,Real.log (n:ℝ)*(K9 B^(m+1)) n
  have ZM:(∑ n ∈ filt,WheelCert.short B n) = ∑ m ∈ range 7,((-1:ℝ)^m/((m:ℝ)+1))*v m:=by
    unfold WheelCert.short
    simp only [v,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [ZM,Finset.mul_sum]
  apply Boxes.sum_ok
  intro m hm
  have hlt:m < 7:=mem_range.mp hm
  have hbox_fine (k:ℕ):Boxes.Contains (EL s q B k c j) (49152 * ∑ n ∈ filt,Real.log (n:ℝ)*(K9 B^k) n):=by
    have hr:=zs3 (s:=s) (q:=q) (B:=B) (k:=k) (c:=c) hs hB hx jl jh
    simp only [Boxes.Contains,EL,Int.cast_natCast]; constructor <;> linarith only [hr.1,hr.2]
  have hbox_idx (k w:ℕ) (f:zf B k → ℕ) (hb:zH s 1 (w - k) f) (hw:k ≤ w) :
      Boxes.Contains (FX s q k w f c j) (49152 * ∑ n ∈ filt,Real.log (n:ℝ)*(K9 B^k) n):=by
    have hr:=zs1 (s:=s) (q:=q) (k:=k) (sl:=w - k) (w:=w) (c:=c) (f:=f) hs hB hx hb (by omega) jl jh
    simp only [Boxes.Contains,FX,Int.cast_natCast]; constructor <;> linarith only [hr.1,hr.2]
  interval_cases m
  · convert Boxes.times_ok (coeff 0) (hbox_fine 1) using 1; norm_num [coeff,v]; ring
  · convert Boxes.times_ok (coeff 1) (hbox_fine 2) using 1; norm_num [coeff,v]; ring
  · convert Boxes.times_ok (coeff 2) (hbox_fine 3) using 1; norm_num [coeff,v]; ring
  · convert Boxes.times_ok (coeff 3) (hbox_idx 4 w4 f4 hb4 hw4) using 1; norm_num [coeff,v]; ring
  · convert Boxes.times_ok (coeff 4) (hbox_idx 5 w5 f5 hb5 hw5) using 1; norm_num [coeff,v]; ring
  · convert Boxes.times_ok (coeff 5) (hbox_idx 6 w6 f6 hb6 hw6) using 1; norm_num [coeff,v]; ring
  · convert Boxes.times_ok (coeff 6) (hbox_idx 7 w7 f7 hb7 hw7) using 1; norm_num [coeff,v]; ring
noncomputable def zmU {j1 j2:ℕ} (h12:j1 ≤ j2) (h2:j2 ≤ 1378559) :
    Tiles.edge j1 ≤ Tiles.edge j2:=by
  have hpos2:0 < Tiles.edge j2:=by
    by_contra! h0
    have hz:Tiles.edge j2 = 0:=by omega
    by_cases hj:0 < j2
    · have:=(TilesChecked.cutoff (j:=0) (n:=1) (by decide) (by decide)).mpr (Nat.zero_le _)
      have hgt:Tiles.edge 0 ≤ Tiles.edge j2:=by
        by_contra! hlt
        have Qo:0 < Tiles.edge j2+1:=by omega
        have hle:=(TilesChecked.cutoff h2 Qo).mp (by omega)
        have h0':YP 1 = 0:=by unfold YP; simp
        rw [hz,Nat.zero_add,h0'] at hle; omega
      have he0:0 < Tiles.edge 0:=by rw [← edgeFast_eq]; decide +kernel
      omega
    · have:j2 = 0:=by omega
      subst this; exact absurd hz (by rw [← edgeFast_eq]; decide +kernel)
  exact (TilesChecked.cutoff (by omega) hpos2).mpr (h12.trans ((TilesChecked.cutoff h2 hpos2).mp le_rfl))
noncomputable def zk1 {s q w4 w5 w6 w7 a j:ℕ}
    {f4:zf B 4 → ℕ} {f5:zf B 5 → ℕ} {f6:zf B 6 → ℕ} {f7:zf B 7 → ℕ}
    (hs:0 < s)
    (hb4:zH s 1 (w4 - 4) f4) (hw4:4 ≤ w4)
    (hb5:zH s 1 (w5 - 5) f5) (hw5:5 ≤ w5)
    (hb6:zH s 1 (w6 - 6) f6) (hw6:6 ≤ w6)
    (hb7:zH s 1 (w7 - 7) f7) (hw7:7 ≤ w7)
    (hj1:J0 ≤ j) (hj2:j ≤ 1378559) :
    ((VX s q w4 w5 w6 w7 f4 f5 f6 f7 a j).lo:ℝ) ≤
      (420*(R:ℝ)) * ∑ k ∈ (range (Tiles.edge j+1)).filter (fun k =>k % q = a % q),WheelCert.short B k ∧
    (420*(R:ℝ)) * ∑ k ∈ (range (Tiles.edge j+1)).filter (fun k =>k % q = a % q),WheelCert.short B k ≤
      ((VX s q w4 w5 w6 w7 f4 f5 f6 f7 a j).hi:ℝ):=by
  have hbig:7000000000 ≤ Tiles.edge j :=
    (by rw [← edgeFast_eq]; decide +kernel:7000000000 ≤ Tiles.edge J0).trans (zmU hj1 hj2)
  have hlog:=TilesChecked.edge_log_ok hj2 hbig
  have hlt:Real.log (Tiles.edge j:ℝ) < ((j:ℝ)+1)/49152:=by linarith only [hlog.2]
  have hok:=ztT (q:=q) (c:=a) hs (by decide:1 ≤ B) (by omega) hb4 hw4 hb5 hw5 hb6 hw6 hb7 hw7 hlog.1 hlt
  simpa [Boxes.Contains,R] using hok
noncomputable def Zl (s k w:ℕ) (useHi:Bool):ℕ :=
  if useHi then k*origin else k*origin+w*s
noncomputable def Y9 (s k w:ℕ) (useHi:Bool):ℕ :=
  if useHi then k*origin+w*s else k*origin
noncomputable def zl (s k w:ℕ):ℕ :=
  (J0 - (k*origin+w*s))/s
noncomputable def zx (s k w:ℕ) (want:Bool):ℕ :=
  let useHi:=if k % 2 = 1 then want else !want
  (J0 - Zl s k w useHi)/s
noncomputable def Zn (s w7:ℕ) (want:Bool):ℕ :=
  (Zl s 7 w7 want - J0+s - 1)/s
noncomputable def K4 (s k w:ℕ) (want:Bool):ℕ :=
  let useHi:=if k % 2 = 1 then want else !want
  if k = 7 then Y9 s 7 w want - s*Zn s w want
  else Y9 s k w useHi+s*zx s k w want
noncomputable def zi6 (s q k c j:ℕ) :
    Un s q B k c j = JR s q k k (index (zc s)) c j:=by
  rw [zdL,JR,show k*(origin+s) = k*origin+k*s by ring]
  refine Finset.sum_congr rfl fun i _ =>by rw [It]
noncomputable def ziV (s q k c j:ℕ) :
    Uf s q B k c j = JN s q k k (index (zc s)) c j:=by
  rw [zdD,JN,show k*(origin+s) = k*origin+k*s by ring]
  refine Finset.sum_congr rfl fun i _ =>by rw [It]
noncomputable def zcu {s q k w c j q0 w0 wEff Lf u:ℕ} {f:zf B k → ℕ} {useHi:Bool}
    (ht:Zl s k w useHi ≤ j) (YW:(j - Zl s k w useHi)/s = q0+u)
    (huL:q0+u < Lf) (hw0:w0 = Y9 s k w useHi) (hwe:wEff = w0+s*q0) :
    (∑ i ∈ range q0,(w0+s*i)*zi q B f c i) +
    (∑ p ∈ range (u+1),(wEff+s*p)*(if q0+p < Lf then zi q B f c (q0+p) else 0)) =
      if useHi then JN s q k w f c j else JR s q k w f c j:=by
  have hr:∑ p ∈ range (u+1),(wEff+s*p)*(if q0+p < Lf then zi q B f c (q0+p) else 0) =
      ∑ p ∈ range (u+1),(w0+s*(q0+p))*zi q B f c (q0+p):=by
    apply Finset.sum_congr rfl; intro p hp
    have hp':=Finset.mem_range.mp hp
    rw [if_pos (by omega),hwe]; ring
  rw [hr,← Finset.sum_range_add]
  cases useHi
  · simp only [Bool.false_eq_true,↓reduceIte,Zl,Y9] at ht YW hw0 ⊢
    unfold JR; rw [if_pos ht,YW,Nat.add_assoc,hw0]
  · simp only [↓reduceIte,Zl,Y9] at ht YW hw0 ⊢
    unfold JN; rw [if_pos ht,YW,Nat.add_assoc,hw0]
noncomputable def zs2 {s q w7 c j sh w0 wEff Lf u:ℕ} {f:zf B 7 → ℕ} {useHi:Bool}
    (hlt_iff:j < Zl s 7 w7 useHi → u < sh)
    (hge_iff:Zl s 7 w7 useHi ≤ j → sh ≤ u ∧ (j - Zl s 7 w7 useHi)/s = u - sh ∧ u - sh < Lf)
    (hw0:w0 = Y9 s 7 w7 useHi) (hsh_le:s*sh ≤ w0) (hwe:wEff = w0 - s*sh) :
    (∑ p ∈ range (u+1),(wEff+s*p)*(if sh ≤ p ∧ p - sh < Lf then zi q B f c (p - sh) else 0)) =
      if useHi then JN s q 7 w7 f c j else JR s q 7 w7 f c j:=by
  by_cases hj:Zl s 7 w7 useHi ≤ j
  · obtain ⟨hsu,YW,huL⟩:=hge_iff hj
    rw [show u+1 = sh+(u - sh+1) by omega,Finset.sum_range_add]
    have hz:∑ p ∈ range sh,(wEff+s*p)*(if sh ≤ p ∧ p - sh < Lf then zi q B f c (p - sh) else 0) = 0:=by
      apply Finset.sum_eq_zero; intro p hp
      rw [if_neg (by have:=Finset.mem_range.mp hp; omega),Nat.mul_zero]
    rw [hz,Nat.zero_add]
    have hr:∑ i ∈ range (u - sh+1),(wEff+s*(sh+i)) *
        (if sh ≤ sh+i ∧ (sh+i) - sh < Lf then zi q B f c ((sh+i) - sh) else 0) =
        ∑ i ∈ range (u - sh+1),(w0+s*i)*zi q B f c i:=by
      apply Finset.sum_congr rfl; intro i hi
      have hi':=Finset.mem_range.mp hi
      rw [if_pos (by omega),Nat.add_sub_cancel_left,hwe,Nat.mul_add,← Nat.add_assoc,
        Nat.sub_add_cancel hsh_le]
    rw [hr]
    cases useHi
    · simp only [Bool.false_eq_true,↓reduceIte,Zl,Y9] at hj YW hw0 ⊢
      unfold JR; rw [if_pos hj,YW,hw0]
    · simp only [↓reduceIte,Zl,Y9] at hj YW hw0 ⊢
      unfold JN; rw [if_pos hj,YW,hw0]
  · have hu:u < sh:=hlt_iff (by omega)
    have hz:∑ p ∈ range (u+1),(wEff+s*p)*(if sh ≤ p ∧ p - sh < Lf then zi q B f c (p - sh) else 0) = 0:=by
      apply Finset.sum_eq_zero; intro p hp
      rw [if_neg (by have:=Finset.mem_range.mp hp; omega),Nat.mul_zero]
    rw [hz]
    cases useHi
    · simp only [Bool.false_eq_true,↓reduceIte,Zl] at hj ⊢; unfold JR; rw [if_neg hj,Finset.sum_empty]
    · simp only [↓reduceIte,Zl] at hj ⊢; unfold JN; rw [if_neg hj,Finset.sum_empty]
noncomputable def znA {q s a j:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (YW:s ∣ zw)
    (hj:J0 ≤ j) :
    let s10:=∑ i ∈ range (zo s 1),count q B (zc s) 1 a i
    let s11:=∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i
    origin*s10+s*s11 = Un s q B 1 a j ∧
    (origin*s10+s*s11)+s*s10 = Uf s q B 1 a j:=by
  intro s10 s11
  have hL:zo s 1 = zw/s:=by simp [zo]
  constructor
  · rw [zdL]
    have hge:1*(origin+s) ≤ j:=by dsimp only [origin,J0] at *; omega
    rw [if_pos hge]
    have hle_r:zo s 1 ≤ (j - 1*(origin+s))/s+1:=by
      rw [hL]
      have hnum:zw ≤ j - (origin+s):=by dsimp only [origin,zw,J0] at *; omega
      exact (Nat.div_le_div_right (by simpa using hnum)).trans (Nat.le_succ _)
    have hsum_eq:∑ i ∈ range ((j - 1*(origin+s))/s+1),(1*origin+s*i)*count q B (zc s) 1 a i =
        ∑ i ∈ range (zo s 1),(origin+s*i)*count q B (zc s) 1 a i:=by
      rw [show (j - 1*(origin+s))/s+1 = zo s 1+((j - 1*(origin+s))/s+1 - zo s 1) by omega,
        Finset.sum_range_add]
      have hz:∑ i ∈ range ((j - 1*(origin+s))/s+1 - zo s 1),
          (1*origin+s*(zo s 1+i))*count q B (zc s) 1 a (zo s 1+i) = 0:=by
        apply Finset.sum_eq_zero; intro i _
        rw [IU (by omega) YW (by rw [hL]; omega),Nat.mul_zero]
      rw [hz,Nat.add_zero]
      exact Finset.sum_congr rfl fun i _ =>by rw [Nat.one_mul]
    rw [hsum_eq]; dsimp only [s10,s11]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>by ring
  · rw [zdD]
    have hge:1*origin ≤ j:=by dsimp only [origin,J0] at *; omega
    rw [if_pos hge]
    have hle_r:zo s 1 ≤ (j - 1*origin)/s+1:=by
      rw [hL]
      have hnum:zw ≤ j - origin:=by dsimp only [origin,zw,J0] at *; omega
      exact (Nat.div_le_div_right (by simpa using hnum)).trans (Nat.le_succ _)
    have hsum_eq:∑ i ∈ range ((j - 1*origin)/s+1),(1*(origin+s)+s*i)*count q B (zc s) 1 a i =
        ∑ i ∈ range (zo s 1),((origin+s)+s*i)*count q B (zc s) 1 a i:=by
      rw [show (j - 1*origin)/s+1 = zo s 1+((j - 1*origin)/s+1 - zo s 1) by omega,
        Finset.sum_range_add]
      have hz:∑ i ∈ range ((j - 1*origin)/s+1 - zo s 1),
          (1*(origin+s)+s*(zo s 1+i))*count q B (zc s) 1 a (zo s 1+i) = 0:=by
        apply Finset.sum_eq_zero; intro i _
        rw [IU (by omega) YW (by rw [hL]; omega),Nat.mul_zero]
      rw [hz,Nat.add_zero]
      exact Finset.sum_congr rfl fun i _ =>by rw [Nat.one_mul]
    rw [hsum_eq]; dsimp only [s10,s11]
    rw [show origin*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) +
        s*(∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i) +
        s*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) =
        (origin+s)*(∑ i ∈ range (zo s 1),count q B (zc s) 1 a i) +
        s*(∑ i ∈ range (zo s 1),i*count q B (zc s) 1 a i) by ring]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>by ring
noncomputable def Kh (N stop ZV ZY:ℕ):Bool :=
  zb (zm 96 stop) fun zdX =>
  zb (Nat.shiftLeft zdX 95) fun topStop =>
  zb (Nat.mul zdX Zm) fun biasStop =>
  zb (Nat.mul zdX (Nat.add Zm (Nat.shiftLeft 1 92))) fun hiStop =>
  zb (zm 96 N) fun zkf =>
  zb (Nat.shiftLeft zkf 95) fun topAll =>
  zb (VB 96 stop ZV) fun loM =>
  zb (VB 96 stop ZY) fun hiM =>
  Nat.beq (Nat.shiftRight ZV (Nat.mul 96 N)) 0 &&
  Nat.beq (Nat.land ZV topAll) 0 &&
  Nat.beq (Nat.shiftRight ZY (Nat.mul 96 N)) 0 &&
  Nat.beq (Nat.land ZY topAll) 0 &&
  Nat.beq (Nat.shiftRight ZV (Nat.mul 96 stop)) 0 &&
  Zq topStop biasStop loM &&
  Zq topStop loM hiStop &&
  Zq topStop biasStop hiM &&
  Zq topStop hiM hiStop &&
  Zq topAll (Nat.mul (Nat.sub zkf zdX) (Nat.sub (Nat.shiftLeft 1 95) 1)) ZY
noncomputable def Fy {N stop ZV ZY:ℕ} (Zu:stop ≤ N)
    (hok:Kh N stop ZV ZY = true) :
    ZV = word (2^96) N (fun i =>ZT 96 i ZV) ∧
    ZY = word (2^96) N (fun i =>ZT 96 i ZY) ∧
    (∀ i < N,ZT 96 i ZV < 2^95 ∧ ZT 96 i ZY < 2^95) ∧
    (∀ i < stop,Zm ≤ ZT 96 i ZV ∧ ZT 96 i ZV ≤ Zm+2^92) ∧
    (∀ i < stop,Zm ≤ ZT 96 i ZY ∧ ZT 96 i ZY ≤ Zm+2^92) ∧
    (∀ i,stop ≤ i → i < N → ZT 96 i ZV = 0 ∧ 2^95 - 1 ≤ ZT 96 i ZY):=by
  unfold Kh at hok
  simp only [bindN_eq,Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=hok
  have hloW:=zlX (by decide:0 < 96) (Nat.eq_of_beq_eq_true h1)
  have hhiW:=zlX (by decide:0 < 96) (Nat.eq_of_beq_eq_true h3)
  have htopAll_hi:Nat.shiftLeft (zm 96 N) 95 =
      Nat.mul (zm 96 N) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 95)) 1) 95):=by
    rw [ZP,Zh,ZP,ZN,ZP,Nat.one_shiftLeft,
      Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  have hlo95:∀ i < N,ZT 96 i ZV < 2^95 :=
    zi3 (by decide) (by decide) (by rw [← htopAll_hi]; exact Nat.eq_of_beq_eq_true h2)
  have hhi95:∀ i < N,ZT 96 i ZY < 2^95 :=
    zi3 (by decide) (by decide) (by rw [← htopAll_hi]; exact Nat.eq_of_beq_eq_true h4)
  have I4:2^95 < 2^96:=Nat.pow_lt_pow_right (by decide) (by decide)
  have hloM:VB 96 stop ZV = word (2^96) stop (fun i =>ZT 96 i ZV):=by
    conv_lhs =>rw [hloW]
    rw [IE (by decide) Zu _ (fun i hi =>(hlo95 i hi).trans I4)]
    exact (Z9 Zu _).symm
  have hhiM:VB 96 stop ZY = word (2^96) stop (fun i =>ZT 96 i ZY):=by
    conv_lhs =>rw [hhiW]
    rw [IE (by decide) Zu _ (fun i hi =>(hhi95 i hi).trans I4)]
    exact (Z9 Zu _).symm
  have htopStop:Nat.shiftLeft (zm 96 stop) 95 = zm 96 stop*2^(96 - 1):=by
    rw [ZP,Nat.shiftLeft_eq]
  have htopAll:Nat.shiftLeft (zm 96 N) 95 = zm 96 N*2^(96 - 1):=by
    rw [ZP,Nat.shiftLeft_eq]
  have hbiasStop:Nat.mul (zm 96 stop) Zm = word (2^96) stop (fun _ =>Zm):=by
    rw [Zh,QG 96 stop (by decide),ZQ]; exact zT fun _ _ =>Nat.one_mul _
  have hhiStop:Nat.mul (zm 96 stop) (Nat.add Zm (Nat.shiftLeft 1 92)) =
      word (2^96) stop (fun _ =>Zm+2^92):=by
    rw [Zh,Zg,ZP,Nat.one_shiftLeft,QG 96 stop (by decide),ZQ]
    exact zT fun _ _ =>Nat.one_mul _
  rw [htopStop,hbiasStop,hloM] at h6
  rw [htopStop,hhiStop,hloM] at h7
  rw [htopStop,hbiasStop,hhiM] at h8
  rw [htopStop,hhiStop,hhiM] at h9
  have h6':=KZ (by decide) (fun _ _ =>by decide +kernel) (fun i hi =>hlo95 i (hi.trans_le Zu)) h6
  have h7':=KZ (by decide) (fun i hi =>hlo95 i (hi.trans_le Zu)) (fun _ _ =>by decide +kernel) h7
  have h8':=KZ (by decide) (fun _ _ =>by decide +kernel) (fun i hi =>hhi95 i (hi.trans_le Zu)) h8
  have h9':=KZ (by decide) (fun i hi =>hhi95 i (hi.trans_le Zu)) (fun _ _ =>by decide +kernel) h9
  have honesDiff:Nat.sub (zm 96 N) (zm 96 stop) =
      word (2^96) N (fun i =>if i < stop then 0 else 1):=by
    rw [ZN,QG 96 N (by decide),QG 96 stop (by decide),
      Z9 Zu,J4 _ _ _ _ (fun i _ =>by split_ifs <;> omega)]
    exact zT fun i _ =>by split_ifs <;> omega
  have hhiTail:Nat.mul (Nat.sub (zm 96 N) (zm 96 stop)) (Nat.sub (Nat.shiftLeft 1 95) 1) =
      word (2^96) N (fun i =>if i < stop then 0 else 2^95 - 1):=by
    rw [Zh,honesDiff,ZN,ZP,Nat.one_shiftLeft,ZQ]
    exact zT fun i _ =>by split_ifs <;> simp
  rw [htopAll,hhiTail,hhiW] at h10
  have h10':=KZ (by decide)
    (fun i _ =>by split_ifs; exact Nat.two_pow_pos _; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    hhi95 h10
  have hloStop0:∀ i,stop ≤ i → i < N → ZT 96 i ZV = 0:=by
    intro i hsi hi
    have hshr0:=Nat.eq_of_beq_eq_true h5
    rw [hloW,EY _ (fun j hj =>(hlo95 j hj).trans I4)] at hshr0
    have hlt:i - stop < N - stop:=by omega
    have hl:=congrArg (ZT 96 (i - stop)) hshr0
    rw [Kp 96 (N - stop) _ (fun j hj =>(hlo95 (stop+j) (by omega)).trans I4) hlt] at hl
    simp only [ZT,Nat.zero_shiftRight,Nat.zero_mod] at hl
    rwa [show stop+(i - stop) = i by omega] at hl
  refine ⟨hloW,hhiW,fun i hi =>⟨hlo95 i hi,hhi95 i hi⟩,
    fun i hi =>⟨h6' i hi,h7' i hi⟩,fun i hi =>⟨h8' i hi,h9' i hi⟩,
    fun i hsi hi =>⟨hloStop0 i hsi hi,by have:=h10' i hi; rwa [if_neg (by omega)] at this⟩⟩
noncomputable def V9 (R W4 stop r sS zcj:ℕ) (msR_W4:List ℕ) (diffLo:ℕ):ℕ :=
  let invHi:=Nat.div (Nat.add (Nat.shiftLeft 1 84) (Nat.sub sS 1)) sS
  let stR:=Nat.div (Nat.add stop (Nat.sub (Nat.sub R 1) r)) R
  zb (Nat.land (Nat.shiftRight diffLo (Nat.mul 96 r)) zcj) fun dr =>
  zb (za5 (Nat.mul 96 R) W4 msR_W4 (Nat.land (Nat.shiftRight (Nat.mul dr invHi) 84) zcj)) fun ar =>
  Nat.add (VB W4 stR ar) (zm W4 stR)
noncomputable def V8 (R W4 stop r sS zcj zro:ℕ) (msR_W4:List ℕ) (diffHi:ℕ):ℕ :=
  let invLo:=Nat.div (Nat.shiftLeft 1 84) sS
  let stR:=Nat.div (Nat.add stop (Nat.sub (Nat.sub R 1) r)) R
  zb (Nat.land (Nat.shiftRight diffHi (Nat.mul 96 r)) zcj) fun dr =>
  zb (za5 (Nat.mul 96 R) W4 msR_W4 (Nat.land (Nat.shiftRight (Nat.mul dr invLo) 84) zcj)) fun ar =>
  Nat.add (VB W4 stR ar) (Nat.mul (Nat.sub zro (zm W4 stR)) ZI)
noncomputable def zgK {N stop req96:ℕ} (Zu:stop ≤ N)
    (hreqW:req96 = word (2^96) N (fun i =>ZT 96 i req96))
    (hreq95:∀ i < N,ZT 96 i req96 < 2^95)
    (hge:∀ i < stop,Zm ≤ ZT 96 i req96) :
    Nat.sub (VB 96 stop req96) (Nat.mul (zm 96 stop) Zm) =
      word (2^96) N (fun i =>if i < stop then ZT 96 i req96 - Zm else 0):=by
  have I4:2^95 < 2^96:=Nat.pow_lt_pow_right (by decide) (by decide)
  rw [ZN,Zh,QG 96 stop (by decide),ZQ]
  conv_lhs =>rw [hreqW]
  rw [IE (by decide) Zu _ (fun i hi =>(hreq95 i hi).trans I4),
    ← Z9 Zu,J4 _ _ _ _ (fun i hi =>by rw [Nat.one_mul]; exact hge i hi),
    Z9 Zu]
  exact zT fun i _ =>by split_ifs with h; rw [Nat.one_mul]; rfl
noncomputable def zgU {N R d M4 r:ℕ} (hR:2 ≤ R) (hr:r < R)
    (hM4:M4 ≤ 2^d) (hRM:N ≤ R*M4)
    (f:ℕ → ℕ) (hf:∀ i < N,f i < 2^96) :
    Nat.land (Nat.shiftRight (word (2^96) N f) (Nat.mul 96 r))
      (Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) =
      word (2^(96*R)) (2^d) (fun m =>if R*m+r < N then f (R*m+r) else 0):=by
  let g:ℕ → ℕ:=fun i =>if i < N then f i else 0
  have hg:∀ i,g i < 2^96:=fun i =>by dsimp only [g]; split_ifs with hi; exact hf i hi; exact Nat.two_pow_pos 96
  have hpad:word (2^96) N f = word (2^96) (M4*R+r) g:=by
    rw [Z9 (by nlinarith:N ≤ M4*R+r)]
  rw [hpad,EY g (fun i _ =>hg i),
    show M4*R+r - r = M4*R by omega,
    zgc (2^96) R M4 (fun j =>g (r+j)),← pow_mul]
  have hblk_lt:∀ m < M4,word (2^96) R (fun t =>g (r+(m*R+t))) < 2^(96*R):=fun m _ =>by
    rw [pow_mul]; exact QD (2^96) R _ (Nat.two_pow_pos 96) (fun t _ =>hg _)
  have VP:Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1) =
      word (2^(96*R)) M4 (fun _ =>2^96 - 1):=by
    rw [Zh,ZN,ZP,Nat.one_shiftLeft,Zh,
      QG (96*R) M4 (by omega),ZQ]
    exact zT fun _ _ =>Nat.one_mul _
  rw [Qy,VP]
  have hshr:=VT (w:=96*R) (n:=M4) (s:=0) (k:=96)
    (by omega) (by omega) (fun m =>word (2^96) R (fun t =>g (r+(m*R+t)))) hblk_lt
  simp only [Nat.shiftRight_zero] at hshr
  rw [hshr]
  have Ye:word (2^(96*R)) M4 (fun m =>word (2^96) R (fun t =>g (r+(m*R+t))) % 2^96) =
      word (2^(96*R)) M4 (fun m =>if R*m+r < N then f (R*m+r) else 0):=by
    refine zT fun m _ =>?_
    have hsplitR:word (2^96) R (fun t =>g (r+(m*R+t))) =
        g (r+m*R)+2^96*word (2^96) (R - 1) (fun t =>g (r+(m*R+(1+t)))):=by
      have hR1:R = 1+(R - 1):=by omega
      rw [show word (2^96) R (fun t =>g (r+(m*R+t))) =
          word (2^96) (1+(R - 1)) (fun t =>g (r+(m*R+t))) by rw [← hR1],
        Words.split (2^96) 1 (R - 1)]
      simp only [word,Finset.sum_range_one,pow_zero,Nat.mul_one,pow_one,Nat.add_zero]
    rw [hsplitR,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hg _),
      show r+m*R = R*m+r by ring]
  rw [Ye,Z9 hM4]
  exact zT fun m _ =>by
    by_cases hm:m < M4
    · rw [if_pos hm]
    · rw [if_neg hm,if_neg (by nlinarith)]
noncomputable def zd9 {R stop r m:ℕ} (hR:0 < R) (hr:r < R) :
    m < (stop+(R - 1 - r))/R ↔ R*m+r < stop:=by
  have hmR:(m+1)*R = R*m+R:=by ring
  constructor
  · intro h
    have h2:(m+1)*R ≤ stop+(R - 1 - r):=(Nat.le_div_iff_mul_le hR).mp h
    rw [hmR] at h2; omega
  · intro h
    exact (Nat.le_div_iff_mul_le hR).mpr (by rw [hmR]; omega)
noncomputable def Js {N R W4 d M4 lenR stop r sS ZV zce diff:ℕ} {ms:List ℕ}
    (hR:2 ≤ R) (hr:r < R) (hW4:96 < W4) (zpP:W4 ≤ 108)
    (Zu:stop ≤ N) (hM4:M4 ≤ 2^d) (hRM:N ≤ R*M4)
    (hlenR:lenR = (N+(R - 1 - r))/R) (hlen_le:lenR ≤ M4)
    (hsS1:1 ≤ sS) (hsS_le:sS ≤ 4422)
    (hreqW:ZV = word (2^96) N (fun i =>ZT 96 i ZV))
    (hreq95:∀ i < N,ZT 96 i ZV < 2^95)
    (hreqB:∀ i < stop,Zm ≤ ZT 96 i ZV ∧ ZT 96 i ZV ≤ Zm+2^92)
    (hmask2:zce = Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1))
    (hms:ms = Vn d (Nat.mul 96 R) W4)
    (hdiff:diff = Nat.sub (VB 96 stop ZV) (Nat.mul (zm 96 stop) Zm)) :
    ∃ tL:ℕ → ℕ,
      V9 R W4 stop r sS zce ms diff = word (2^W4) lenR tL ∧
      (∀ m < lenR,tL m < 2^93) ∧
      (∀ m < lenR,R*m+r < stop → ZT 96 (R*m+r) ZV ≤ Zm+sS*tL m) ∧
      (∀ m < lenR,stop ≤ R*m+r → tL m = 0):=by
  subst hmask2; subst hms; subst hdiff
  let diffFn:ℕ → ℕ:=fun i =>if i < stop then ZT 96 i ZV - Zm else 0
  have hdiff_le92:∀ i < N,diffFn i ≤ 2^92:=fun i _ =>by
    dsimp only [diffFn]; split_ifs with h; have:=(hreqB i h).2; omega; exact Nat.zero_le _
  have hdiff_lt96:∀ i < N,diffFn i < 2^96:=fun i hi =>
    lt_of_le_of_lt (hdiff_le92 i hi) (Nat.pow_lt_pow_right (by decide) (by decide))
  set invHi:=(2^84+(sS - 1))/sS
  have hinv_le:invHi ≤ 2^84:=by
    have h1:2^84+(sS - 1) ≤ 2^84*sS:=by
      have hmul:2^84*sS = 2^84+2^84*(sS - 1):=by
        calc 2^84*sS = 2^84*(1+(sS - 1)):=by rw [Nat.add_sub_cancel' hsS1]
          _ = 2^84+2^84*(sS - 1):=by rw [Nat.mul_add,Nat.mul_one]
      rw [hmul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 84)) _
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hinv_ge:2^84 ≤ sS*invHi:=by
    have hdm:=Nat.div_add_mod (2^84+(sS - 1)) sS
    have Ye:(2^84+(sS - 1)) % sS ≤ sS - 1:=by have:=Nat.mod_lt (2^84+(sS - 1)) (by omega:0 < sS); omega
    dsimp only [invHi]; omega
  set stR:=(stop+(R - 1 - r))/R
  have hstR_le:stR ≤ lenR:=by rw [hlenR]; exact Nat.div_le_div_right (by omega)
  have hstR_2d:stR ≤ 2^d:=hstR_le.trans (hlen_le.trans hM4)
  unfold V9
  simp only [bindN_eq]
  rw [zgK Zu hreqW hreq95 (fun i hi =>(hreqB i hi).1),
    zgU hR hr hM4 hRM diffFn hdiff_lt96]
  have hinv_eq:Nat.div (Nat.add (Nat.shiftLeft 1 84) (Nat.sub sS 1)) sS = invHi:=by
    simp [invHi,KH,Nat.one_shiftLeft]
  have hstR_eq:Nat.div (Nat.add stop (Nat.sub (Nat.sub R 1) r)) R = stR:=rfl
  let g1:ℕ → ℕ:=fun m =>(if R*m+r < N then diffFn (R*m+r) else 0)*invHi
  have hmul_inv:Nat.mul (word (2^(96*R)) (2^d) (fun m =>if R*m+r < N then diffFn (R*m+r) else 0)) invHi =
      word (2^(96*R)) (2^d) g1:=by rw [Zh,ZQ]
  rw [hinv_eq,hstR_eq,hmul_inv]
  have hg1_lt:∀ m < 2^d,g1 m < 2^(96*R):=fun m _ =>by
    dsimp only [g1]
    have h1:(if R*m+r < N then diffFn (R*m+r) else 0) ≤ 2^92:=by
      split_ifs with h; exact hdiff_le92 _ h; exact Nat.zero_le _
    have h2:(if R*m+r < N then diffFn (R*m+r) else 0)*invHi ≤ 2^92*2^84:=Nat.mul_le_mul h1 hinv_le
    have h3:2^92*2^84 < 2^(96*R):=by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt h2 h3
  have hq_le92:∀ m < 2^d,g1 m/2^84 ≤ 2^92:=fun m _ =>by
    dsimp only [g1]
    have h1:(if R*m+r < N then diffFn (R*m+r) else 0) ≤ 2^92:=by
      split_ifs with h; exact hdiff_le92 _ h; exact Nat.zero_le _
    have h2:(if R*m+r < N then diffFn (R*m+r) else 0)*invHi ≤ 2^92*2^84:=Nat.mul_le_mul h1 hinv_le
    exact (Nat.div_le_div_right h2).trans (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 84)])
  have zfp:Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1) =
      word (2^(96*R)) (2^d) (fun m =>if m < M4 then 2^96 - 1 else 0):=by
    rw [Zh,ZN,ZP,Nat.one_shiftLeft,Zh,
      QG (96*R) M4 (by omega),ZQ,Z9 hM4]
    exact zT fun m _ =>by split_ifs <;> simp
  have hsh_and:Nat.land (Nat.shiftRight (word (2^(96*R)) (2^d) g1) 84)
      (Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) =
      word (2^(96*R)) (2^d) (fun m =>g1 m/2^84):=by
    have hg1_zero:∀ m,M4 ≤ m → g1 m = 0:=fun m hm =>by dsimp only [g1]; rw [if_neg (by nlinarith),Nat.zero_mul]
    have h1:=VT (w:=96*R) (n:=2^d) (s:=84) (k:=96) (by omega) (by omega) g1 hg1_lt
    have hfit_q:∀ m < 2^d,g1 m/2^84 < 2^96:=fun m hm =>
      lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by decide))
    have hfit_w:∀ m < 2^d,g1 m/2^84 < 2^(96*R):=fun m hm =>
      (hfit_q m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h1':(word (2^(96*R)) (2^d) g1 >>> 84) &&& word (2^(96*R)) (2^d) (fun _ =>2^96 - 1) =
        word (2^(96*R)) (2^d) (fun m =>g1 m/2^84):=by
      refine h1.trans (zT fun m hm =>?_)
      rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (hfit_q m hm)]
    rw [Qy,Qv,zfp]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and,QI (by omega) _ hfit_w]
    have htb_m:(word (2^(96*R)) (2^d) (fun m =>if m < M4 then 2^96 - 1 else 0)).testBit j =
        (decide (j/(96*R) < M4) && (word (2^(96*R)) (2^d) (fun _ =>2^96 - 1)).testBit j):=by
      rw [QI (by omega) _ (fun _ _ =>by split_ifs; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide) |>.trans_le (Nat.pow_le_pow_right (by decide) (by omega)); exact Nat.two_pow_pos _),
          QI (by omega) _ (fun _ _ =>(Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      by_cases hlt:j/(96*R) < M4
      · rw [decide_eq_true hlt,decide_eq_true (hlt.trans_le hM4),if_pos hlt]; simp
      · rw [decide_eq_false hlt,if_neg hlt]; simp
    rw [htb_m]
    by_cases hlt:j/(96*R) < M4
    · rw [decide_eq_true hlt,Bool.true_and,← Nat.testBit_and,h1',QI (by omega) _ hfit_w]
    · rw [decide_eq_false hlt,Bool.false_and,Bool.and_false]
      by_cases h2:j/(96*R) < 2^d
      · rw [decide_eq_true h2,Bool.true_and,hg1_zero _ (by omega),Nat.zero_div,Nat.zero_testBit]
      · rw [decide_eq_false h2,Bool.false_and]
  rw [hsh_and,zfZ,Zh,
    Pd d (96*R) W4 (by omega) (by omega) (fun m =>g1 m/2^84)
      (fun m hm =>lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by omega)))]
  rw [IE (by omega) hstR_2d _ (fun m hm =>lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by omega))),
    ← Z9 hstR_2d,Zg,QG W4 stR (by omega),Z2,Z9 hstR_le]
  refine ⟨fun m =>if m < stR then g1 m/2^84+1 else 0,rfl,?_,?_,?_⟩
  · intro m hm; dsimp only; split_ifs with hs
    · have h1:=hq_le92 m (hm.trans_le (hlen_le.trans hM4))
      have h2:2^92+1 < 2^93:=by decide +kernel
      omega
    · exact Nat.two_pow_pos 93
  · intro m hm hst
    dsimp only
    have hms:m < stR:=(zd9 (by omega) hr).mpr hst
    rw [if_pos hms]
    have hltN:R*m+r < N:=hst.trans_le Zu
    have hd_eq:g1 m = (ZT 96 (R*m+r) ZV - Zm)*invHi:=by
      dsimp only [g1,diffFn]; rw [if_pos hltN,if_pos hst]
    set D:=ZT 96 (R*m+r) ZV - Zm
    set a:=D*invHi/2^84
    have hdiv_lt:D*invHi < (a+1)*2^84:=by
      have hdm:=Nat.div_add_mod (D*invHi) (2^84)
      have Ye:=Nat.mod_lt (D*invHi) (Nat.two_pow_pos 84)
      dsimp only [a]; nlinarith
    have hmul1:D*2^84 ≤ sS*(D*invHi):=by
      calc D*2^84 ≤ D*(sS*invHi):=Nat.mul_le_mul_left D hinv_ge
        _ = sS*(D*invHi):=by ring
    have hmul2:sS*(D*invHi) < (sS*(a+1))*2^84:=by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hdiv_lt (by omega)
    have zxd:D ≤ sS*(a+1):=(Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul1 hmul2)).le
    rw [hd_eq]; change ZT 96 (R*m+r) ZV ≤ Zm+sS*(a+1)
    have hgeB:=(hreqB _ hst).1
    omega
  · intro m _ hge
    dsimp only
    have hns:¬ m < stR:=fun h =>by have:=(zd9 (by omega) hr).mp h; omega
    rw [if_neg hns]
noncomputable def Jr {N R W4 d M4 lenR stop r sS ZY zce zkg diff:ℕ} {ms:List ℕ}
    (hR:2 ≤ R) (hr:r < R) (hW4:96 < W4) (zpP:W4 ≤ 108)
    (Zu:stop ≤ N) (hM4:M4 ≤ 2^d) (hRM:N ≤ R*M4)
    (hlenR:lenR = (N+(R - 1 - r))/R) (hlen_le:lenR ≤ M4)
    (hsS1:1 ≤ sS) (hsS_le:sS ≤ 4422)
    (hreqW:ZY = word (2^96) N (fun i =>ZT 96 i ZY))
    (hreq95:∀ i < N,ZT 96 i ZY < 2^95)
    (hreqB:∀ i < stop,Zm ≤ ZT 96 i ZY ∧ ZT 96 i ZY ≤ Zm+2^92)
    (hmask2:zce = Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1))
    (honesW4:zkg = zm W4 lenR)
    (hms:ms = Vn d (Nat.mul 96 R) W4)
    (hdiff:diff = Nat.sub (VB 96 stop ZY) (Nat.mul (zm 96 stop) Zm)) :
    ∃ tH:ℕ → ℕ,
      V8 R W4 stop r sS zce zkg ms diff = word (2^W4) lenR tH ∧
      (∀ m < lenR,tH m < 2^93) ∧
      (∀ m < lenR,R*m+r < stop → Zm+sS*tH m ≤ ZT 96 (R*m+r) ZY) ∧
      (∀ m < lenR,stop ≤ R*m+r → tH m = ZI):=by
  subst hmask2; subst honesW4; subst hms; subst hdiff
  let diffFn:ℕ → ℕ:=fun i =>if i < stop then ZT 96 i ZY - Zm else 0
  have hdiff_le92:∀ i < N,diffFn i ≤ 2^92:=fun i _ =>by
    dsimp only [diffFn]; split_ifs with h; have:=(hreqB i h).2; omega; exact Nat.zero_le _
  have hdiff_lt96:∀ i < N,diffFn i < 2^96:=fun i hi =>
    lt_of_le_of_lt (hdiff_le92 i hi) (Nat.pow_lt_pow_right (by decide) (by decide))
  set invLo:=2^84/sS
  have hinv_le:invLo ≤ 2^84:=Nat.div_le_self _ _
  have hinv_prod:sS*invLo ≤ 2^84:=Nat.mul_div_le (2^84) sS
  set stR:=(stop+(R - 1 - r))/R
  have hstR_le:stR ≤ lenR:=by rw [hlenR]; exact Nat.div_le_div_right (by omega)
  have hstR_2d:stR ≤ 2^d:=hstR_le.trans (hlen_le.trans hM4)
  unfold V8
  simp only [bindN_eq]
  rw [zgK Zu hreqW hreq95 (fun i hi =>(hreqB i hi).1),
    zgU hR hr hM4 hRM diffFn hdiff_lt96]
  have hinv_eq:Nat.div (Nat.shiftLeft 1 84) sS = invLo:=by simp [invLo,KH,Nat.one_shiftLeft]
  have hstR_eq:Nat.div (Nat.add stop (Nat.sub (Nat.sub R 1) r)) R = stR:=rfl
  let g1:ℕ → ℕ:=fun m =>(if R*m+r < N then diffFn (R*m+r) else 0)*invLo
  have hmul_inv:Nat.mul (word (2^(96*R)) (2^d) (fun m =>if R*m+r < N then diffFn (R*m+r) else 0)) invLo =
      word (2^(96*R)) (2^d) g1:=by rw [Zh,ZQ]
  rw [hinv_eq,hstR_eq,hmul_inv]
  have hg1_lt:∀ m < 2^d,g1 m < 2^(96*R):=fun m _ =>by
    dsimp only [g1]
    have h1:(if R*m+r < N then diffFn (R*m+r) else 0) ≤ 2^92:=by
      split_ifs with h; exact hdiff_le92 _ h; exact Nat.zero_le _
    have h2:(if R*m+r < N then diffFn (R*m+r) else 0)*invLo ≤ 2^92*2^84:=Nat.mul_le_mul h1 hinv_le
    have h3:2^92*2^84 < 2^(96*R):=by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt h2 h3
  have hq_le92:∀ m < 2^d,g1 m/2^84 ≤ 2^92:=fun m _ =>by
    dsimp only [g1]
    have h1:(if R*m+r < N then diffFn (R*m+r) else 0) ≤ 2^92:=by
      split_ifs with h; exact hdiff_le92 _ h; exact Nat.zero_le _
    have h2:(if R*m+r < N then diffFn (R*m+r) else 0)*invLo ≤ 2^92*2^84:=Nat.mul_le_mul h1 hinv_le
    exact (Nat.div_le_div_right h2).trans (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 84)])
  have zfp:Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1) =
      word (2^(96*R)) (2^d) (fun m =>if m < M4 then 2^96 - 1 else 0):=by
    rw [Zh,ZN,ZP,Nat.one_shiftLeft,Zh,
      QG (96*R) M4 (by omega),ZQ,Z9 hM4]
    exact zT fun m _ =>by split_ifs <;> simp
  have hsh_and:Nat.land (Nat.shiftRight (word (2^(96*R)) (2^d) g1) 84)
      (Nat.mul (zm (Nat.mul 96 R) M4) (Nat.sub (Nat.shiftLeft 1 96) 1)) =
      word (2^(96*R)) (2^d) (fun m =>g1 m/2^84):=by
    have hg1_zero:∀ m,M4 ≤ m → g1 m = 0:=fun m hm =>by dsimp only [g1]; rw [if_neg (by nlinarith),Nat.zero_mul]
    have h1:=VT (w:=96*R) (n:=2^d) (s:=84) (k:=96) (by omega) (by omega) g1 hg1_lt
    have hfit_q:∀ m < 2^d,g1 m/2^84 < 2^96:=fun m hm =>
      lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by decide))
    have hfit_w:∀ m < 2^d,g1 m/2^84 < 2^(96*R):=fun m hm =>
      (hfit_q m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h1':(word (2^(96*R)) (2^d) g1 >>> 84) &&& word (2^(96*R)) (2^d) (fun _ =>2^96 - 1) =
        word (2^(96*R)) (2^d) (fun m =>g1 m/2^84):=by
      refine h1.trans (zT fun m hm =>?_)
      rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (hfit_q m hm)]
    rw [Qy,Qv,zfp]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and,QI (by omega) _ hfit_w]
    have htb_m:(word (2^(96*R)) (2^d) (fun m =>if m < M4 then 2^96 - 1 else 0)).testBit j =
        (decide (j/(96*R) < M4) && (word (2^(96*R)) (2^d) (fun _ =>2^96 - 1)).testBit j):=by
      rw [QI (by omega) _ (fun _ _ =>by split_ifs; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide) |>.trans_le (Nat.pow_le_pow_right (by decide) (by omega)); exact Nat.two_pow_pos _),
          QI (by omega) _ (fun _ _ =>(Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      by_cases hlt:j/(96*R) < M4
      · rw [decide_eq_true hlt,decide_eq_true (hlt.trans_le hM4),if_pos hlt]; simp
      · rw [decide_eq_false hlt,if_neg hlt]; simp
    rw [htb_m]
    by_cases hlt:j/(96*R) < M4
    · rw [decide_eq_true hlt,Bool.true_and,← Nat.testBit_and,h1',QI (by omega) _ hfit_w]
    · rw [decide_eq_false hlt,Bool.false_and,Bool.and_false]
      by_cases h2:j/(96*R) < 2^d
      · rw [decide_eq_true h2,Bool.true_and,hg1_zero _ (by omega),Nat.zero_div,Nat.zero_testBit]
      · rw [decide_eq_false h2,Bool.false_and]
  rw [hsh_and,zfZ,Zh,
    Pd d (96*R) W4 (by omega) (by omega) (fun m =>g1 m/2^84)
      (fun m hm =>lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by omega)))]
  rw [IE (by omega) hstR_2d _ (fun m hm =>lt_of_le_of_lt (hq_le92 m hm) (Nat.pow_lt_pow_right (by decide) (by omega))),
    ← Z9 hstR_2d,Z9 hstR_le]
  have honesDiff:Nat.mul (Nat.sub (zm W4 lenR) (zm W4 stR)) ZI =
      word (2^W4) lenR (fun m =>if m < stR then 0 else ZI):=by
    rw [Zh,ZN,QG W4 lenR (by omega),QG W4 stR (by omega),
      Z9 hstR_le,J4 _ _ _ _ (fun m _ =>by split_ifs <;> omega),ZQ]
    exact zT fun m _ =>by split_ifs <;> simp
  rw [Zg,honesDiff,Z2]
  have hcomb:word (2^W4) lenR (fun m =>(if m < stR then g1 m/2^84 else 0)+(if m < stR then 0 else ZI)) =
      word (2^W4) lenR (fun m =>if m < stR then g1 m/2^84 else ZI) :=
    zT fun m _ =>by split_ifs <;> omega
  rw [hcomb]
  refine ⟨fun m =>if m < stR then g1 m/2^84 else ZI,rfl,?_,?_,?_⟩
  · intro m hm; dsimp only; split_ifs with hs
    · exact lt_of_le_of_lt (hq_le92 m (hm.trans_le (hlen_le.trans hM4))) (Nat.pow_lt_pow_right (by decide) (by decide))
    · decide +kernel
  · intro m hm hst
    dsimp only
    have hms:m < stR:=(zd9 (by omega) hr).mpr hst
    rw [if_pos hms]
    have hltN:R*m+r < N:=hst.trans_le Zu
    have hd_eq:g1 m = (ZT 96 (R*m+r) ZY - Zm)*invLo:=by
      dsimp only [g1,diffFn]; rw [if_pos hltN,if_pos hst]
    set D:=ZT 96 (R*m+r) ZY - Zm
    set a:=D*invLo/2^84
    have h1:a*2^84 ≤ D*invLo:=Nat.div_mul_le_self _ _
    have h2:sS*a*2^84 ≤ D*2^84:=by
      calc sS*a*2^84 = sS*(a*2^84):=by ring
        _ ≤ sS*(D*invLo):=Nat.mul_le_mul_left sS h1
        _ = D*(sS*invLo):=by ring
        _ ≤ D*2^84:=Nat.mul_le_mul_left D hinv_prod
    have h3:sS*a ≤ D:=Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos 84)
    rw [hd_eq]; change Zm+sS*a ≤ ZT 96 (R*m+r) ZY
    have hgeB:=(hreqB _ hst).1
    omega
  · intro m _ hge
    dsimp only
    have hns:¬ m < stR:=fun h =>by have:=(zd9 (by omega) hr).mp h; omega
    rw [if_neg hns]
noncomputable def EK {q N stop J2 topV ZV ZY:ℕ} (hq:ScanData.EffMod q)
    (Zu:stop ≤ N)
    (honesV:J2 = zm 96 N) (htopV:topV = Nat.mul J2 (Nat.shiftLeft 1 95))
    (hreq:Kh N stop ZV ZY = true)
    {sLoFn sHiFn:ℕ → ℕ}
    (hsLo70:∀ i < N,sLoFn i < 2^70)
    (hsHi70:∀ i < N,sHiFn i < 2^70)
    (hlo:∀ i < stop,ZT 96 i ZV ≤ Zm+zQ q*sLoFn i)
    (hhi:∀ i < stop,Zm+zQ q*sHiFn i ≤ ZT 96 i ZY) :
    Zq topV ZV
      (Nat.add (Nat.mul J2 Zm) (Nat.mul (word (2^96) N sLoFn) (zQ q))) = true ∧
    Zq topV
      (Nat.add (Nat.mul J2 Zm) (Nat.mul (word (2^96) N sHiFn) (zQ q)))
      ZY = true:=by
  obtain ⟨hloW,hhiW,h95,_,_,htail⟩:=Fy Zu hreq
  have hsS_le:zQ q ≤ 4422:=by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have htop:topV = zm 96 N*2^(96 - 1):=by
    rw [htopV,honesV,Zh,ZP,Nat.one_shiftLeft]
  have Ug:J2 = word (2^96) N (fun _ =>1):=honesV.trans (QG 96 N (by decide))
  have hlin (f:ℕ → ℕ) :
      Nat.add (Nat.mul J2 Zm) (Nat.mul (word (2^96) N f) (zQ q)) =
        word (2^96) N (fun i =>Zm+zQ q*f i):=by
    rw [Zg,Zh,Zh,Ug,ZQ,ZQ,Z2]
    exact zT fun i _ =>by ring
  have hcap95:Zm+4423*2^70 < 2^95:=by decide +kernel
  have hfit95 (f:ℕ → ℕ) (hf:∀ i < N,f i < 2^70):∀ i < N,Zm+zQ q*f i < 2^(96 - 1) :=
    fun i hi =>lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_lt_mul'' (by omega:zQ q < 4423) (hf i hi)).le _) hcap95
  rw [htop,hlin,hlin]
  constructor
  · conv_lhs =>rw [hloW]
    exact zi4 (by decide) (fun i hi =>(h95 i hi).1) (hfit95 sLoFn hsLo70) fun i hi =>by
      by_cases hs:i < stop
      · exact hlo i hs
      · rw [(htail i (by omega) hi).1]; exact Nat.zero_le _
  · conv_lhs =>rw [hhiW]
    exact zi4 (by decide) (hfit95 sHiFn hsHi70) (fun i hi =>(h95 i hi).2) fun i hi =>by
      by_cases hs:i < stop
      · exact hhi i hs
      · have h1:=hfit95 sHiFn hsHi70 i hi
        have h2:=(htail i (by omega) hi).2
        omega
noncomputable def zf2 (W W2 zcg x:ℕ):ℕ × ℕ × ℕ :=
  zb x fun x =>
  zb (Nat.land x zcg) fun x0 =>
  zb (Nat.land (Nat.shiftRight x W) zcg) fun x1 =>
  zb (Nat.land (Nat.shiftRight x W2) zcg) fun x2 =>
  (x0,x1,x2)
noncomputable def ET (W W2 b3m1 J7 zcg x:ℕ):ℕ × ℕ :=
  zep (zf2 W W2 zcg x) fun c0 c1 c2 =>
  zb (Nat.mod c0 J7) fun r0 =>
  zb (Nat.mod c1 J7) fun r1 =>
  zb (Nat.mod c2 J7) fun r2 =>
  let a0:=Nat.mod r0 b3m1; let b0:=Nat.div r0 b3m1
  let a1:=Nat.mod r1 b3m1; let b1:=Nat.div r1 b3m1
  let a2:=Nat.mod r2 b3m1; let b2:=Nat.div r2 b3m1
  let s0:=Nat.add a0 (Nat.add a1 a2)
  let s1:=Nat.add (Nat.mul 3 (Nat.add b0 (Nat.add b1 b2))) (Nat.add a1 (Nat.mul 2 a2))
  (s0,s1)
noncomputable def zk7 {W P3 L:ℕ} (hW:0 < W) (hLP:L ≤ 3*P3)
    (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^W) :
    let g:ℕ → ℕ:=fun i =>if i < L then f i else 0
    zf2 W (2*W) (Nat.mul (zm (3*W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1)) (word (2^W) L f) =
      (word (2^(3*W)) P3 (fun t =>g (3*t)),
       word (2^(3*W)) P3 (fun t =>g (3*t+1)),
       word (2^(3*W)) P3 (fun t =>g (3*t+2))):=by
  intro g
  have hg:∀ i,g i < 2^W:=fun i =>by dsimp only [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos W
  have hpad:word (2^W) L f = word (2^(3*W)) P3 (fun t =>g (3*t)+g (3*t+1)*2^W+g (3*t+2)*2^(2*W)):=by
    rw [Z9 hLP,show 3*P3 = P3*3 by ring,zgc (2^W) 3 P3 g,← pow_mul,show W*3 = 3*W by ring]
    refine zT fun t _ =>?_
    simp only [word,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.add_zero,
      pow_zero,pow_one,Nat.mul_one,← pow_mul,show W*2 = 2*W by ring,show t*3 = 3*t by ring]
    simp only [Nat.mul_zero,pow_zero,Nat.mul_one]
  have hblk_lt:∀ t < P3,g (3*t)+g (3*t+1)*2^W+g (3*t+2)*2^(2*W) < 2^(3*W):=fun t _ =>by
    have h0:=hg (3*t); have h1:=hg (3*t+1); have h2:=hg (3*t+2)
    have hp2:2^(2*W) = 2^W*2^W:=by rw [two_mul,pow_add]
    have hp3:2^(3*W) = 2^W*2^(2*W):=by rw [← pow_add,show W+2*W = 3*W by omega]
    nlinarith
  have VP:Nat.mul (zm (3*W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1) =
      word (2^(3*W)) P3 (fun _ =>2^W - 1):=by
    rw [Zh,ZN,ZP,Nat.one_shiftLeft,QG (3*W) P3 (by omega),ZQ]
    exact zT fun _ _ =>Nat.one_mul _
  unfold zf2
  simp only [bindN_eq,Qy,Qv,hpad,VP]
  have hp2:2^(2*W) = 2^W*2^W:=by rw [two_mul,pow_add]
  have h0:=VT (w:=3*W) (n:=P3) (s:=0) (k:=W) (by omega) (by omega) _ hblk_lt
  have h1:=VT (w:=3*W) (n:=P3) (s:=W) (k:=W) (by omega) (by omega) _ hblk_lt
  have h2:=VT (w:=3*W) (n:=P3) (s:=2*W) (k:=W) (by omega) (by omega) _ hblk_lt
  simp only [Nat.shiftRight_zero] at h0
  rw [h0,h1,h2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine zT fun t _ =>?_
    rw [show g (3*t)+g (3*t+1)*2^W+g (3*t+2)*2^(2*W) =
        g (3*t)+2^W*(g (3*t+1)+g (3*t+2)*2^W) by rw [hp2]; ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hg _)]
  · refine zT fun t _ =>?_
    rw [Nat.shiftRight_eq_div_pow,
      show g (3*t)+g (3*t+1)*2^W+g (3*t+2)*2^(2*W) =
        g (3*t)+2^W*(g (3*t+1)+g (3*t+2)*2^W) by rw [hp2]; ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos W),Nat.div_eq_of_lt (hg _),Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hg _)]
  · refine zT fun t _ =>?_
    rw [Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2*W)),
      Nat.div_eq_of_lt (by have:=hg (3*t); have:=hg (3*t+1); rw [hp2]; nlinarith),
      Nat.zero_add,Nat.mod_eq_of_lt (hg _)]
noncomputable def zui {W W2 b3m1 J7 Uo P3 L:ℕ} (hW1:26 ≤ W) (hW2:W ≤ 27)
    (I8:W2 = 2*W) (hb1:b3m1 = 2^(3*W) - 1) (hb2:J7 = (2^(3*W) - 1)*(2^(3*W) - 1))
    (VP:Uo = Nat.mul (zm (3*W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hP3:P3 ≤ 255268) (hLP:L ≤ 3*P3)
    (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^W) :
    ET W W2 b3m1 J7 Uo (word (2^W) L f) =
      (∑ i ∈ range L,f i,∑ i ∈ range L,i*f i):=by
  subst I8; subst hb1; subst hb2; subst VP
  let g:ℕ → ℕ:=fun i =>if i < L then f i else 0
  have hg:∀ i,g i < 2^W:=fun i =>by dsimp only [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos W
  have hcap0:∀ r,∑ t ∈ range P3,g (3*t+r) < 2^(3*W) - 1:=fun r =>by
    calc _ ≤ ∑ _t ∈ range P3,2^W:=Finset.sum_le_sum fun t _ =>(hg _).le
      _ = P3*2^W:=by simp
      _ < 2^(3*W) - 1:=by
        have h1:P3*2^W ≤ 255268*2^27:=Nat.mul_le_mul hP3 (Nat.pow_le_pow_right (by decide) hW2)
        have h2:255268*2^27 < 2^(3*26) - 1:=by decide +kernel
        have h3:2^(3*26) - 1 ≤ 2^(3*W) - 1:=Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        omega
  have hcap1:∀ r,∑ t ∈ range P3,t*g (3*t+r) < 2^(3*W) - 1:=fun r =>by
    calc _ ≤ ∑ _t ∈ range P3,P3*2^W:=Finset.sum_le_sum fun t ht =>Nat.mul_le_mul (Finset.mem_range.mp ht).le (hg _).le
      _ = P3*(P3*2^W):=by simp
      _ < 2^(3*W) - 1:=by
        have h1:P3*(P3*2^W) ≤ 255268*(255268*2^27) :=
          Nat.mul_le_mul hP3 (Nat.mul_le_mul hP3 (Nat.pow_le_pow_right (by decide) hW2))
        have h2:255268*(255268*2^27) < 2^(3*26) - 1:=by decide +kernel
        have h3:2^(3*26) - 1 ≤ 2^(3*W) - 1:=Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        omega
  have hm0:=zaT (w:=3*W) (L:=P3) (by omega) (fun t =>g (3*t)) (hcap0 0) (hcap1 0)
  have hm1:=zaT (w:=3*W) (L:=P3) (by omega) (fun t =>g (3*t+1)) (hcap0 1) (hcap1 1)
  have hm2:=zaT (w:=3*W) (L:=P3) (by omega) (fun t =>g (3*t+2)) (hcap0 2) (hcap1 2)
  unfold ET
  rw [zgs,zk7 (by omega) hLP f hf]
  simp only [bindN_eq,Kc,KH,Zg,Zh]
  rw [hm0.1,hm0.2,hm1.1,hm1.2,hm2.1,hm2.2]
  have hsum_split:∀ (n:ℕ) (h:ℕ → ℕ),∑ i ∈ range (3*n),h i =
      (∑ t ∈ range n,h (3*t))+(∑ t ∈ range n,h (3*t+1))+(∑ t ∈ range n,h (3*t+2)):=by
    intro n h; induction n with
    | zero =>simp
    | succ k ih =>
      rw [show 3*(k+1) = 3*k+3 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring
  have hpad_sum:∀ (h:ℕ → ℕ),(∑ i ∈ range L,h i*f i) = ∑ i ∈ range (3*P3),h i*g i:=by
    intro h; rw [show 3*P3 = L+(3*P3 - L) by omega,Finset.sum_range_add]
    have hz:∑ i ∈ range (3*P3 - L),h (L+i)*g (L+i) = 0 :=
      Finset.sum_eq_zero fun i _ =>by dsimp only [g]; rw [if_neg (by omega),Nat.mul_zero]
    rw [hz,Nat.add_zero]; exact Finset.sum_congr rfl fun i hi =>by dsimp only [g]; rw [if_pos (Finset.mem_range.mp hi)]
  refine Prod.ext ?_ ?_
  · dsimp only; have h0:=hpad_sum (fun _ =>1); simp only [Nat.one_mul] at h0; rw [h0,hsum_split P3 g]; ring
  · dsimp only; have h1:=hpad_sum (fun i =>i); rw [h1,hsum_split P3 (fun i =>i*g i)]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ =>by ring
noncomputable def zbB (W q0 mW wSmall:ℕ):ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,s0,s1 =>(s0,s1)
  | t+1,s0,s1 =>
    let v:=Nat.land (Nat.shiftRight wSmall (Nat.mul t W)) mW
    zbB W q0 mW wSmall t (Nat.add s0 v) (Nat.add s1 (Nat.mul (Nat.add q0 t) v))
noncomputable def zdj (W k q0 w:ℕ):ℕ × ℕ :=
  let mW:=Nat.sub (Nat.shiftLeft 1 W) 1
  zb (Nat.land w (Nat.sub (Nat.shiftLeft 1 (Nat.mul k W)) 1)) fun wSmall =>
  zbB W q0 mW wSmall k 0 0
noncomputable def zgT {W k q0 win:ℕ} (hW:0 < W) (hk:k ≤ win)
    (f:ℕ → ℕ) (hf:∀ i < win,f i < 2^W) :
    zdj W k q0 (word (2^W) win f) =
      (∑ t ∈ range k,f t,∑ t ∈ range k,(q0+t)*f t):=by
  unfold zdj; rw [bindN_eq]
  have Fd:Nat.land (word (2^W) win f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul k W)) 1) =
      word (2^W) k f:=by
    rw [show Nat.mul k W = Nat.mul W k from Nat.mul_comm _ _,K5 f hf]
    exact zT fun i hi =>by rw [if_pos (by omega)]
  rw [Fd]
  have hgen:∀ n ≤ k,∀ s0 s1,
      zbB W q0 (Nat.sub (Nat.shiftLeft 1 W) 1) (word (2^W) k f) n s0 s1 =
        (s0 + ∑ t ∈ range n,f t,s1 + ∑ t ∈ range n,(q0+t)*f t):=by
    intro n; induction n with
    | zero =>intro _ s0 s1; simp [zbB]
    | succ n ih =>
      intro hn s0 s1; unfold zbB
      have hv:Nat.land (Nat.shiftRight (word (2^W) k f) (Nat.mul n W)) (Nat.sub (Nat.shiftLeft 1 W) 1) = f n:=by
        have hl:=Kp W k f (fun i hi =>hf i (by omega)) (by omega:n < k)
        dsimp only [ZT] at hl
        rw [Qy,Qv,ZN,ZP,Nat.one_shiftLeft,
          Nat.and_two_pow_sub_one_eq_mod,show Nat.mul n W = W*n by rw [Zh]; ring]
        exact hl
      rw [hv,ih (by omega),Finset.sum_range_succ,Finset.sum_range_succ]
      simp only [Zg,Zh]
      exact Prod.ext (by ring) (by ring)
  simpa using hgen k le_rfl 0 0
noncomputable def IN (W q0 Y4 cWord:ℕ):ℕ :=
  Nat.land (Nat.shiftRight cWord (Nat.mul W q0)) Y4
noncomputable def zcy (W sh Y4 cWord:ℕ):ℕ :=
  Nat.land (Nat.shiftLeft cWord (Nat.mul W sh)) Y4
noncomputable def zf1 {W q0 L win Y4:ℕ} (VP:Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul W win)) 1)
    (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^W) :
    IN W q0 Y4 (word (2^W) L f) =
      word (2^W) win (fun p =>if q0+p < L then f (q0+p) else 0):=by
  subst VP; unfold IN
  rw [EY f hf,K5 _ (fun i hi =>hf (q0+i) (by omega))]
  exact zT fun p _ =>by by_cases h:p < L - q0; rw [if_pos h,if_pos (by omega)]; rw [if_neg h,if_neg (by omega)]
noncomputable def zf0 {W sh L win Y4:ℕ} (VP:Y4 = Nat.sub (Nat.shiftLeft 1 (Nat.mul W win)) 1)
    (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^W) :
    zcy W sh Y4 (word (2^W) L f) =
      word (2^W) win (fun p =>if sh ≤ p ∧ p - sh < L then f (p - sh) else 0):=by
  subst VP; unfold zcy
  rw [Ft f,K5 _ (fun i hi =>by split_ifs with h; exact Nat.two_pow_pos W; exact hf (i - sh) (by omega))]
  exact zT fun p _ =>by
    by_cases h1:p < sh+L
    · rw [if_pos h1]; by_cases h2:p < sh; rw [if_pos h2,if_neg (by omega)]; rw [if_neg h2,if_pos (by omega)]
    · rw [if_neg h1,if_neg (by omega)]
noncomputable def zum {q c k:ℕ} (hc:1 ≤ c) (idx:zf B k → ℕ) (a q0c:ℕ) :
    (∑ t ∈ range q0c,zi q B idx a t = ∑ i ∈ range (c*q0c),zi q B (zq c idx) a i) ∧
    (c * ∑ t ∈ range q0c,t*zi q B idx a t = ∑ i ∈ range (c*q0c),i*zi q B (zq c idx) a i):=by
  have hsplit:∀ (g:ℕ → ℕ),∑ i ∈ range (c*q0c),g i = ∑ t ∈ range q0c,∑ r ∈ range c,g (t*c+r):=by
    intro g; induction q0c with
    | zero =>simp
    | succ n ih =>rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]; congr 1; apply Finset.sum_congr rfl; intro r _; rw [Nat.mul_comm]
  constructor
  · rw [hsplit]; refine Finset.sum_congr rfl fun t _ =>?_
    symm; rw [Finset.sum_eq_single 0]
    · rw [Nat.add_zero,KA hc,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel _ (by omega)]
    · intro r hr hne
      have hrlt:=Finset.mem_range.mp hr
      rw [KA hc,show (t*c+r) % c = r by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hrlt],if_neg hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · rw [hsplit,Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ =>?_
    symm; rw [Finset.sum_eq_single 0]
    · rw [Nat.add_zero,KA hc,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel _ (by omega)]; ring
    · intro r hr hne
      have hrlt:=Finset.mem_range.mp hr
      rw [KA hc,show (t*c+r) % c = r by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hrlt],if_neg hne,Nat.mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
noncomputable def zdi (s c W W2 b3m1 J7 Uo k w qm q0c rem mq ck wkA wk:ℕ):ℕ × ℕ :=
  Yq (ET W W2 b3m1 J7 Uo (Nat.land ck mq)) fun a0 a1 =>
  Yq (zdj W rem (Nat.mul c q0c) wkA) fun r0 r1 =>
  Yq (zdj W w qm wk) fun e0 e1 =>
  zb (Nat.add a0 r0) fun b0 =>
  zb (Nat.add (Nat.mul c a1) r1) fun b1 =>
  zb (Nat.add (Nat.mul (Nat.mul k origin) b0) (Nat.mul s b1)) fun pLo =>
  zb (Nat.add (Nat.mul (Nat.add (Nat.mul k origin) (Nat.mul w s)) (Nat.add b0 e0)) (Nat.mul s (Nat.add b1 e1))) fun pHi =>
  (pLo,pHi)
noncomputable def zI (s c W W2 b3m1 J7 Uo IG dWin IF k w qm mq:ℕ) (cs:List ℕ):List (ℕ × ℕ × ℕ) :=
  let q0c:=Nat.div qm c
  let rem:=Nat.mod qm c
  if Nat.beq c 1 then
    cs.map fun ck =>
      zb (IN W qm IG ck) fun wk =>
      Yq (zdi s 1 W W2 b3m1 J7 Uo k w qm qm 0 mq ck wk wk) fun pLo pHi =>
      (wk,pLo,pHi)
  else
    zd (Q8 dWin W (Nat.mul c W)) fun zrf =>
    cs.map fun ck =>
      zb (VI W (Nat.mul c W) zrf (IN W q0c IF ck)) fun wkA =>
      zb (IN W rem IG wkA) fun wk =>
      Yq (zdi s c W W2 b3m1 J7 Uo k w qm q0c rem mq ck wkA wk) fun pLo pHi =>
      (wk,pLo,pHi)
noncomputable def Zt (q s k w:ℕ) (f:zf B k → ℕ) (Lf qm win:ℕ) (res:List ℕ) (es:List (ℕ × ℕ × ℕ)):Prop :=
  es.length = res.length ∧
  ∀ idx < res.length,
    let a:=res.getD idx 0
    es.getD idx (0,0,0) =
      (word (2^zV s) win (fun p =>if qm+p < Lf then zi q B f a (qm+p) else 0),
       ∑ i ∈ range qm,(k*origin+s*i)*zi q B f a i,
       ∑ i ∈ range (qm+w),(k*origin+w*s+s*i)*zi q B f a i)
noncomputable def zY:zW = 2^(3*26) - 1:=by decide +kernel
noncomputable def zZ:zX = (2^(3*26) - 1)*(2^(3*26) - 1):=by decide +kernel
noncomputable def V6:V0 = 2^(3*27) - 1:=by decide +kernel
noncomputable def V7:V1 = (2^(3*27) - 1)*(2^(3*27) - 1):=by decide +kernel
noncomputable def zrs {q s c W W2 b3m1 J7 Uo IG dWin winC IF mq P3 k w Lc qm win:ℕ}
    {idx:zf B k → ℕ} {res cs:List ℕ}
    (hc1:1 ≤ c)
    (hWs:W = zV s) (hW1:26 ≤ W) (hW2:W ≤ 27) (I8:W2 = 2*W)
    (hb1:b3m1 = 2^(3*W) - 1) (hb2:J7 = (2^(3*W) - 1)*(2^(3*W) - 1))
    (hmask3:Uo = Nat.mul (zm (3*W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hmaskWin:IG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W win)) 1)
    (hmaskWinC:IF = Nat.sub (Nat.shiftLeft 1 (Nat.mul W winC)) 1)
    (hmq:mq = Nat.sub (Nat.shiftLeft 1 (Nat.mul (qm/c) W)) 1)
    (hP3:P3 ≤ 255268) (hq0P:qm/c ≤ 3*P3) (hqmL:qm+w ≤ c*Lc)
    (hwinC_pow:winC ≤ 2^dWin) (hrem_win:qm % c+win ≤ winC*c) (hw_win:w ≤ win)
    (YX:∀ a i,i < Lc → zi q B idx a i < 2^zV s)
    (hc:zS q s idx Lc res cs) :
    Zt q s k w (zq c idx) (c*Lc) qm win res
      (zI s c W W2 b3m1 J7 Uo IG dWin IF k w qm mq cs):=by
  subst hWs
  set W:=zV s
  have KE:0 < W:=by omega
  set q0c:=qm/c
  set rem:=qm % c
  have hqm_eq:c*q0c+rem = qm:=Nat.div_add_mod qm c
  have hq0c_le:q0c ≤ Lc:=by
    have:c*q0c ≤ c*Lc:=by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hpre_pair:∀ (a:ℕ) (wkA wk:ℕ) (winA:ℕ) (gA:ℕ → ℕ),
      rem ≤ winA →
      (∀ j < winA,gA j < 2^W) →
      (∀ j < rem,gA j = if c*q0c+j < c*Lc then zi q B (zq c idx) a (c*q0c+j) else 0) →
      wkA = word (2^W) winA gA →
      wk = word (2^W) win (fun p =>if qm+p < c*Lc then zi q B (zq c idx) a (qm+p) else 0) →
      zdi s c W W2 b3m1 J7 Uo k w qm q0c rem mq
        (word (2^W) Lc (zi q B idx a)) wkA wk =
        (∑ i ∈ range qm,(k*origin+s*i)*zi q B (zq c idx) a i,
         ∑ i ∈ range (qm+w),(k*origin+w*s+s*i)*zi q B (zq c idx) a i):=by
    intro a wkA wk winA gA hremA hgA_fit hgA_eq hwkA hwk
    have hfitF:∀ i < c*Lc,zi q B (zq c idx) a i < 2^W:=fun i hi =>by
      rw [KA hc1]; split_ifs
      · exact YX a (i/c) ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm]))
      · exact Nat.two_pow_pos W
    have hmask':Nat.land (word (2^W) Lc (zi q B idx a)) mq = word (2^W) q0c (zi q B idx a):=by
      rw [hmq,show Nat.mul q0c W = Nat.mul W q0c from Nat.mul_comm _ _,K5 _ (YX a)]
      exact zT fun i hi =>by rw [if_pos (by omega)]
    unfold zdi
    rw [Kg,hmask',zui hW1 hW2 I8 hb1 hb2 hmask3 hP3 hq0P _ (fun i hi =>YX a i (by omega)),
        Kg,hwkA,zgT KE hremA gA hgA_fit,
        Kg,hwk,zgT KE hw_win _ (fun p _ =>by split_ifs with h; exact hfitF _ h; exact Nat.two_pow_pos W)]
    simp only [bindN_eq,Zg,Zh]
    have hrf:=zum (q:=q) hc1 idx a q0c
    have hr0:∑ t ∈ range rem,gA t = ∑ t ∈ range rem,zi q B (zq c idx) a (c*q0c+t) :=
      Finset.sum_congr rfl fun t ht =>by
        have ht':=Finset.mem_range.mp ht; rw [hgA_eq t ht',if_pos (by omega)]
    have hr1:∑ t ∈ range rem,(c*q0c+t)*gA t = ∑ t ∈ range rem,(c*q0c+t)*zi q B (zq c idx) a (c*q0c+t) :=
      Finset.sum_congr rfl fun t ht =>by
        have ht':=Finset.mem_range.mp ht; rw [hgA_eq t ht',if_pos (by omega)]
    have he0:∑ t ∈ range w,(if qm+t < c*Lc then zi q B (zq c idx) a (qm+t) else 0) =
        ∑ t ∈ range w,zi q B (zq c idx) a (qm+t) :=
      Finset.sum_congr rfl fun t ht =>by rw [if_pos (by have:=Finset.mem_range.mp ht; omega)]
    have he1:∑ t ∈ range w,(qm+t)*(if qm+t < c*Lc then zi q B (zq c idx) a (qm+t) else 0) =
        ∑ t ∈ range w,(qm+t)*zi q B (zq c idx) a (qm+t) :=
      Finset.sum_congr rfl fun t ht =>by rw [if_pos (by have:=Finset.mem_range.mp ht; omega)]
    rw [hrf.1,hrf.2,hr0,hr1,he0,he1,
        ← Finset.sum_range_add (f:=zi q B (zq c idx) a),
        ← Finset.sum_range_add (f:=fun i =>i*zi q B (zq c idx) a i),hqm_eq,
        ← Finset.sum_range_add (f:=zi q B (zq c idx) a),
        ← Finset.sum_range_add (f:=fun i =>i*zi q B (zq c idx) a i)]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>by ring
    · dsimp only; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>by ring
  unfold zI
  by_cases hc_eq:c = 1
  · subst hc_eq
    simp only [Nat.beq_refl,↓reduceIte]
    refine ⟨by rw [List.length_map,hc.1],fun i hi =>?_⟩
    have hi_cs:i < cs.length:=by rw [hc.1]; exact hi
    simp only [List.getD,List.getElem?_map,List.getElem?_eq_getElem hi_cs,Option.map_some,Option.getD_some,bindN_eq,Kg]
    have hcs_i:cs[i] = word (2^W) Lc (zi q B idx (res.getD i 0)):=by
      have h:=hc.2 i hi; simpa only [List.getD,List.getElem?_eq_getElem hi_cs,Option.getD_some] using h
    have hwk:IN W qm IG cs[i] =
        word (2^W) win (fun p =>if qm+p < 1*Lc then zi q B (zq 1 idx) (res.getD i 0) (qm+p) else 0):=by
      rw [hcs_i,zf1 hmaskWin _ (YX (res.getD i 0))]
      refine zT fun p _ =>by simp only [Nat.one_mul,KA (by decide:1 ≤ 1),Nat.mod_one,↓reduceIte,Nat.div_one]
    have hrem0:rem = 0:=Nat.mod_one qm
    have hq0c1:q0c = qm:=Nat.div_one qm
    have hpre:=hpre_pair (res.getD i 0)
      (word (2^W) win (fun p =>if qm+p < 1*Lc then zi q B (zq 1 idx) (res.getD i 0) (qm+p) else 0))
      (word (2^W) win (fun p =>if qm+p < 1*Lc then zi q B (zq 1 idx) (res.getD i 0) (qm+p) else 0)) win _
      (by rw [hrem0]; exact Nat.zero_le _)
      (fun p _ =>by
        split_ifs with h
        · rw [KA (by decide:1 ≤ 1),Nat.mod_one,if_pos rfl,Nat.div_one]
          exact YX _ _ (by omega)
        · exact Nat.two_pow_pos W)
      (fun j hj =>by rw [hrem0] at hj; omega) rfl rfl
    rw [hrem0,hq0c1] at hpre
    rw [hwk,hcs_i,hpre]; rfl
  · have hbn:Nat.beq c 1 = false:=Bool.eq_false_iff.mpr fun h =>hc_eq (Nat.eq_of_beq_eq_true h)
    rw [hbn,if_neg Bool.false_ne_true,zbk]
    refine ⟨by rw [List.length_map,hc.1],fun i hi =>?_⟩
    have hi_cs:i < cs.length:=by rw [hc.1]; exact hi
    simp only [List.getD,List.getElem?_map,List.getElem?_eq_getElem hi_cs,Option.map_some,Option.getD_some,bindN_eq,Kg]
    have hcs_i:cs[i] = word (2^W) Lc (zi q B idx (res.getD i 0)):=by
      have h:=hc.2 i hi; simpa only [List.getD,List.getElem?_eq_getElem hi_cs,Option.getD_some] using h
    set a:=res.getD i 0
    have hwkC:IN W q0c IF cs[i] =
        word (2^W) (2^dWin) (fun t =>if t < winC ∧ q0c+t < Lc then zi q B idx a (q0c+t) else 0):=by
      rw [hcs_i,zf1 hmaskWinC _ (YX a),Z9 hwinC_pow]
      exact zT fun t _ =>by by_cases h1:t < winC <;> by_cases h2:q0c+t < Lc <;> simp [h1,h2]
    let gA:ℕ → ℕ:=fun j =>if j < winC*c ∧ c*q0c+j < c*Lc then zi q B (zq c idx) a (c*q0c+j) else 0
    have hwkA:VI W (Nat.mul c W) (Q8 dWin W (Nat.mul c W)) (IN W q0c IF cs[i]) =
        word (2^W) (2^dWin*c) gA:=by
      rw [hwkC,Zh,zaG KE hc1 _ (fun t _ =>by split_ifs with h; exact YX a _ h.2; exact Nat.two_pow_pos W)]
      refine zT fun j _ =>?_
      dsimp only [gA]
      rw [KA hc1,Nat.mul_add_mod]
      by_cases Ye:j % c = 0
      · rw [if_pos Ye,if_pos Ye]
        have YW:(c*q0c+j)/c = q0c+j/c:=by rw [Nat.mul_add_div (by omega)]
        have hlt1:j/c < winC ↔ j < winC*c:=Nat.div_lt_iff_lt_mul (by omega)
        have hlt2:q0c+j/c < Lc ↔ c*q0c+j < c*Lc:=by
          have hjc:c*(j/c) = j:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero Ye)
          constructor
          · intro h; have:c*(q0c+j/c) < c*Lc:=Nat.mul_lt_mul_of_pos_left h (by omega); rw [Nat.mul_add,hjc] at this; exact this
          · intro h; rw [← hjc,← Nat.mul_add] at h; exact Nat.lt_of_mul_lt_mul_left h
        simp only [YW,hlt1,hlt2]
      · rw [if_neg Ye,if_neg Ye]; split_ifs <;> rfl
    have hgA_fit:∀ j < 2^dWin*c,gA j < 2^W:=fun j _ =>by
      dsimp only [gA]; split_ifs with h
      · rw [KA hc1]; split_ifs
        · exact YX a _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm Lc c]; exact h.2))
        · exact Nat.two_pow_pos W
      · exact Nat.two_pow_pos W
    have hwk:IN W rem IG (VI W (Nat.mul c W) (Q8 dWin W (Nat.mul c W)) (IN W q0c IF cs[i])) =
        word (2^W) win (fun p =>if qm+p < c*Lc then zi q B (zq c idx) a (qm+p) else 0):=by
      rw [hwkA,zf1 hmaskWin gA hgA_fit]
      refine zT fun p hp =>?_
      have hp1:rem+p < 2^dWin*c:=lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right c hwinC_pow)
      have hp2:rem+p < winC*c:=by omega
      rw [if_pos hp1]; dsimp only [gA]
      rw [show c*q0c+(rem+p) = qm+p by omega]
      by_cases hl:qm+p < c*Lc
      · rw [if_pos ⟨hp2,hl⟩,if_pos hl]
      · rw [if_neg (fun h =>hl h.2),if_neg hl]
    have hremA:rem ≤ 2^dWin*c:=le_trans (by omega:rem ≤ winC*c) (Nat.mul_le_mul_right c hwinC_pow)
    have hgA_eq:∀ j < rem,gA j = if c*q0c+j < c*Lc then zi q B (zq c idx) a (c*q0c+j) else 0:=fun j hj =>by
      dsimp only [gA]; have h1:j < winC*c:=by omega
      by_cases h2:c*q0c+j < c*Lc; rw [if_pos ⟨h1,h2⟩,if_pos h2]; rw [if_neg (fun h =>h2 h.2),if_neg h2]
    have hpre:=hpre_pair a (word (2^W) (2^dWin*c) gA)
      (word (2^W) win (fun p =>if qm+p < c*Lc then zi q B (zq c idx) a (qm+p) else 0))
      (2^dWin*c) gA hremA hgA_fit hgA_eq rfl rfl
    rw [KH,Kc,hwk,hwkA,hcs_i,hpre]; rfl
noncomputable def QO (W Yd x:ℕ):ℕ × ℕ :=
  zb x fun x =>
  zb (Nat.land x Yd) fun ev =>
  zb (Nat.land (Nat.shiftRight x W) Yd) fun od =>
  (ev,od)
noncomputable def ER {W W2 M Yd:ℕ} (hW:0 < W) (hW2:W2 = 2*W)
    (VP:Yd = Nat.mul (zm W2 M) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (f:ℕ → ℕ) (hf:∀ i < 2*M,f i < 2^W) :
    QO W Yd (word (2^W) (2*M) f) =
      (word (2^W2) M (fun r =>f (2*r)),
       word (2^W2) M (fun r =>f (2*r+1))):=by
  subst hW2; subst VP
  have hgrp:word (2^W) (2*M) f = word (2^(2*W)) M (fun r =>f (2*r)+f (2*r+1)*2^W):=by
    rw [show 2*M = M*2 by ring,BitCore.word_pair_group,← pow_add,show W+W = 2*W by omega]
  have YX:∀ r < M,f (2*r)+f (2*r+1)*2^W < 2^(2*W):=fun r hr =>by
    have h0:=hf (2*r) (by omega); have h1:=hf (2*r+1) (by omega)
    have hp2:2^(2*W) = 2^W*2^W:=by rw [two_mul,pow_add]
    nlinarith
  have VP:Nat.mul (zm (2*W) M) (Nat.sub (Nat.shiftLeft 1 W) 1) =
      word (2^(2*W)) M (fun _ =>2^W - 1):=by
    rw [Zh,ZN,ZP,Nat.one_shiftLeft,QG (2*W) M (by omega),ZQ]
    exact zT fun _ _ =>Nat.one_mul _
  unfold QO
  simp only [bindN_eq,Qy,Qv,hgrp,VP]
  have h0:=VT (w:=2*W) (n:=M) (s:=0) (k:=W) (by omega) (by omega) _ YX
  have h1:=VT (w:=2*W) (n:=M) (s:=W) (k:=W) (by omega) (by omega) _ YX
  simp only [Nat.shiftRight_zero] at h0
  rw [h0,h1]
  refine Prod.ext (zT fun r hr =>?_) (zT fun r hr =>?_)
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf (2*r) (by omega))]
  · rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
      Nat.div_eq_of_lt (hf (2*r) (by omega)),Nat.zero_add,Nat.mod_eq_of_lt (hf (2*r+1) (by omega))]
noncomputable def zla {Qe P6 L:ℕ}
    (VP:Qe = Nat.mul (zm 48 P6) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (hP6:P6 ≤ 123344) (hLP:L ≤ 3*P6)
    (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^8) :
    ET 16 32 zcM zcN Qe (word (2^16) L f) =
      (∑ i ∈ range L,f i,∑ i ∈ range L,i*f i):=by
  subst VP
  have zoW:2^8 < 2^16:=by decide
  have hf16:∀ i < L,f i < 2^16:=fun i hi =>(hf i hi).trans zoW
  let g:ℕ → ℕ:=fun i =>if i < L then f i else 0
  have hg:∀ i,g i < 2^8:=fun i =>by dsimp only [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos 8
  have hB1:zcM = 2^48 - 1:=by decide +kernel
  have hB2:zcN = (2^48 - 1)*(2^48 - 1):=by decide +kernel
  have hcap0:∀ r,∑ t ∈ range P6,g (3*t+r) < 2^48 - 1:=fun r =>by
    calc _ ≤ ∑ _t ∈ range P6,2^8:=Finset.sum_le_sum fun t _ =>(hg _).le
      _ = P6*2^8:=by simp
      _ < 2^48 - 1:=lt_of_le_of_lt (Nat.mul_le_mul_right _ hP6) (by decide +kernel)
  have hcap1:∀ r,∑ t ∈ range P6,t*g (3*t+r) < 2^48 - 1:=fun r =>by
    calc _ ≤ ∑ _t ∈ range P6,P6*2^8:=Finset.sum_le_sum fun t ht =>Nat.mul_le_mul (Finset.mem_range.mp ht).le (hg _).le
      _ = P6*(P6*2^8):=by simp
      _ < 2^48 - 1:=lt_of_le_of_lt (Nat.mul_le_mul hP6 (Nat.mul_le_mul_right _ hP6)) (by decide +kernel)
  have hm0:=zaT (w:=48) (L:=P6) (by decide) (fun t =>g (3*t)) (hcap0 0) (hcap1 0)
  have hm1:=zaT (w:=48) (L:=P6) (by decide) (fun t =>g (3*t+1)) (hcap0 1) (hcap1 1)
  have hm2:=zaT (w:=48) (L:=P6) (by decide) (fun t =>g (3*t+2)) (hcap0 2) (hcap1 2)
  unfold ET
  rw [zgs,show (32:ℕ) = 2*16 by decide,show (48:ℕ) = 3*16 by decide,
      zk7 (W:=16) (P3:=P6) (by decide) hLP f hf16,show 3*16 = 48 by decide]
  simp only [bindN_eq,Kc,KH,Zg,Zh,hB1,hB2]
  rw [hm0.1,hm0.2,hm1.1,hm1.2,hm2.1,hm2.2]
  have hsum_split:∀ (n:ℕ) (h:ℕ → ℕ),∑ i ∈ range (3*n),h i =
      (∑ t ∈ range n,h (3*t))+(∑ t ∈ range n,h (3*t+1))+(∑ t ∈ range n,h (3*t+2)):=by
    intro n h; induction n with
    | zero =>simp
    | succ k ih =>
      rw [show 3*(k+1) = 3*k+3 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring
  have hpad_sum:∀ (h:ℕ → ℕ),(∑ i ∈ range L,h i*f i) = ∑ i ∈ range (3*P6),h i*g i:=by
    intro h; rw [show 3*P6 = L+(3*P6 - L) by omega,Finset.sum_range_add]
    have hz:∑ i ∈ range (3*P6 - L),h (L+i)*g (L+i) = 0 :=
      Finset.sum_eq_zero fun i _ =>by dsimp only [g]; rw [if_neg (by omega),Nat.mul_zero]
    rw [hz,Nat.add_zero]; exact Finset.sum_congr rfl fun i hi =>by dsimp only [g]; rw [if_pos (Finset.mem_range.mp hi)]
  refine Prod.ext ?_ ?_
  · dsimp only; have h0:=hpad_sum (fun _ =>1); simp only [Nat.one_mul] at h0; rw [h0,hsum_split P6 g]; ring
  · dsimp only; have h1:=hpad_sum (fun i =>i); rw [h1,hsum_split P6 (fun i =>i*g i)]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ =>by ring
noncomputable def zcD (Qq Qe x:ℕ):ℕ × ℕ :=
  Yq (QO 8 Qq x) fun ev od =>
  Yq (ET 16 32 zcM zcN Qe ev) fun e0 e1 =>
  Yq (ET 16 32 zcM zcN Qe od) fun o0 o1 =>
  (Nat.add e0 o0,Nat.add (Nat.mul 2 (Nat.add e1 o1)) o0)
noncomputable def zf5 {Qq Qe M2 P6 L:ℕ}
    (hL:L = 2*M2) (hMP:M2 ≤ 3*P6) (hP6:P6 ≤ 123344)
    (hmask2:Qq = Nat.mul (zm 16 M2) (Nat.sub (Nat.shiftLeft 1 8) 1))
    (hmask3:Qe = Nat.mul (zm 48 P6) (Nat.sub (Nat.shiftLeft 1 16) 1))
    (f:ℕ → ℕ) (hf:∀ i < L,f i < 2^8) :
    zcD Qq Qe (word (2^8) L f) =
      (∑ i ∈ range L,f i,∑ i ∈ range L,i*f i):=by
  subst hL; unfold zcD
  rw [Kg,ER (W:=8) (W2:=16) (M:=M2) (by decide) (by decide) hmask2 f hf,
      Kg,zla hmask3 hP6 hMP _ (fun r hr =>hf (2*r) (by omega)),
      Kg,zla hmask3 hP6 hMP _ (fun r hr =>hf (2*r+1) (by omega))]
  simp only [Zg,Zh]
  have hsum2:∀ (n:ℕ) (h:ℕ → ℕ),∑ i ∈ range (2*n),h i =
      (∑ r ∈ range n,h (2*r))+(∑ r ∈ range n,h (2*r+1)):=by
    intro n h; induction n with
    | zero =>simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+2 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
          Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring
  refine Prod.ext ?_ ?_
  · rw [hsum2 M2 f]
  · rw [hsum2 M2 (fun i =>i*f i)]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ =>by ring
noncomputable def Q9 {α:Type}:PUnit → α → α
  | PUnit.unit,x =>x
noncomputable def Vi {α:Type} (u:PUnit) (x:α):Q9 u x = x:=by
  cases u; rfl
noncomputable def zj {x:ℕ} {f:ℕ → Bool} {Q:Prop}
    (h:zb x f = true) (cont:∀ y,y = x → f y = true → Q):Q:=by
  rw [bindN_eq] at h; exact cont _ rfl h
noncomputable def ze {x:List ℕ} {f:List ℕ → Bool} {Q:Prop}
    (h:zd x f = true) (cont:∀ y,y = x → f y = true → Q):Q:=by
  rw [zbk] at h; exact cont _ rfl h
noncomputable def zN {x:List (ℕ × ℕ × ℕ)} {f:List (ℕ × ℕ × ℕ) → Bool} {Q:Prop}
    (h:zF x f = true) (cont:∀ y,y = x → f y = true → Q):Q:=by
  rw [E1] at h; exact cont _ rfl h
noncomputable def zu {x:ℕ} {g:ℕ → Bool} {Q:Prop} (h:zb x g = true) (cont:∀ y,y = x → g y = true → Q):Q :=
  zj h cont
noncomputable def Vo {x:List ℕ} {g:List ℕ → Bool} {Q:Prop} (h:zd x g = true) (cont:∀ y,y = x → g y = true → Q):Q :=
  ze h cont
noncomputable def zua {x:ℕ × ℕ} {g:ℕ → ℕ → Bool} {Q:Prop} (h:Yq x g = true)
    (cont:∀ a b,(a,b) = x → g a b = true → Q):Q:=by
  rcases hx:x with ⟨a,b⟩; rw [hx,Kg] at h; exact cont a b hx.symm h
noncomputable def zcC {x:ℕ × ℕ × ℕ × ℕ} {g:ℕ → ℕ → ℕ → ℕ → Bool} {Q:Prop} (h:Io x g = true)
    (cont:∀ a b c d,(a,b,c,d) = x → g a b c d = true → Q):Q:=by
  rcases hx:x with ⟨a,b,c,d⟩; rw [hx,zeq] at h; exact cont a b c d hx.symm h
abbrev mSh (a b:ℕ):ℕ:=Nat.sub (Nat.shiftLeft 1 (Nat.mul a b)) 1
noncomputable def zmm {s M N:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4) (hM:M ≤ 255) (hN:N ≤ 255) :
    4*M*N < 2^zV s:=by
  have hW:26 ≤ zV s:=by unfold zV; split_ifs <;> omega
  have h1 : 4 * M * N < 2 ^ 26 := by have : 4 * M * N ≤ 4 * 255 * 255 := by nlinarith
                                     omega
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) hW)
noncomputable def sqT {α:Type} {x:α}:true = true → x = x:=fun _ =>rfl
noncomputable def sqF {P:Prop}:false = true → P:=fun h =>absurd h Bool.false_ne_true
noncomputable def zt {q s k L L':ℕ} {idx:zf B k → ℕ} {res xs:List ℕ}
    (hx:zS q s idx L res xs) (YX:∀ a i,i < L → zi q B idx a i < 2^zV s)
    (hle:L' ≤ L) :
    zS q s idx L' res (zs (zV s) L' xs) :=
  zqF hle YX hx
noncomputable def zK {q s k d L L2:ℕ} {idx:zf B k → ℕ} {res xs:List ℕ}
    (hx:zS q s idx L2 res xs)
    (za:(Nat.beq L2 (2*L) && Nat.ble (2*L) (2^(d+1))) = true)
    (YX:∀ a i,i < L → zi q B (FO idx) a i < 2^zV s) :
    zS q s (FO idx) L res (zG d (zV s) xs):=by
  obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp za
  have hL2:=Nat.eq_of_beq_eq_true h1; subst hL2
  exact zqE (Nat.le_of_ble_eq_true h2) YX hx
noncomputable def F7 (q s W M N La Lb Lc S:ℕ):Bool :=
  Nat.ble 1 q && Nat.ble 1 s && Nat.ble s 4 && Nat.beq W (zV s) &&
  Nat.ble 1 M && Nat.ble 1 N && Nat.ble M 255 && Nat.ble N 255 &&
  Nat.ble (La+Lb+1) S && Nat.ble Lc S
noncomputable def zbp {q s W M N La Lb Lc S:ℕ} (h:F7 q s W M N La Lb Lc S = true) :
    0 < q ∧ 1 ≤ s ∧ s ≤ 4 ∧ W = zV s ∧
    1 ≤ M ∧ 1 ≤ N ∧ M < 256 ∧ N < 256 ∧ 4*M*N < 2^zV s ∧ La+Lb+1 ≤ S ∧ Lc ≤ S:=by
  unfold F7 at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=h
  have hs1:=Nat.le_of_ble_eq_true h2; have hs4:=Nat.le_of_ble_eq_true h3
  have hM:=Nat.le_of_ble_eq_true h7; have hN:=Nat.le_of_ble_eq_true h8
  exact ⟨Nat.le_of_ble_eq_true h1,hs1,hs4,Nat.eq_of_beq_eq_true h4,
    Nat.le_of_ble_eq_true h5,Nat.le_of_ble_eq_true h6,by omega,by omega,
    zmm hs1 hs4 hM hN,Nat.le_of_ble_eq_true h9,Nat.le_of_ble_eq_true h10⟩
noncomputable def YT {q s W ka kb La Lb Lc M N S g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hv:JA q M N g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    (hA:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (hB:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hC:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hsq:isSq = true → ys = xs) (hc:F7 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Yp W M N S Lc isSq xs ys):=by
  obtain ⟨h1,_,_,hW,hM1,hN1,hM2,hN2,h4MN,hS,Vv⟩:=zbp hc; subst hW
  exact zub h1 hM1 hN1 hM2 hN2 (by nlinarith) hA hB hC hLa hLb hS Vv hsq hv hx hy
noncomputable def VL {q s W ka kb La Lb Lc M N S g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hv:JA q (2*M) N g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    (hA:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (hB:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hC:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hsq:isSq = true → ys = xs) (hc:F7 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Vz W M N S Lc isSq xs ys):=by
  obtain ⟨h1,_,_,hW,hM1,hN1,hM2,hN2,h4MN,hS,Vv⟩:=zbp hc; subst hW
  exact zuc h1 hM1 hN1 hM2 hN2 (by nlinarith) hA hB hC hLa hLb hS Vv hsq hv hx hy
noncomputable def Z5 {q s W ka kb La Lb Lc M N S h0 g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hv:Ku q M N h0 g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    (hA:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (hB:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hC:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hsq:isSq = true → ys = xs) (hc:F7 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (ZZ W M N S Lc isSq xs ys):=by
  obtain ⟨h1,_,_,hW,hM1,hN1,hM2,hN2,h4MN,hS,Vv⟩:=zbp hc; subst hW
  exact zue h1 hM1 hN1 hM2 hN2 (by nlinarith) hA hB hC hLa hLb hS Vv hsq hv hx hy
noncomputable def Ji {q s W ka kb La Lb Lc M N S h1 h2 g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hv:EX q M N h1 h2 g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    (hA:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (hB:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hC:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hsq:isSq = true → ys = xs) (hc:F7 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (VY W M N S Lc isSq xs ys):=by
  obtain ⟨hq1,_,_,hW,hM1,hN1,hM2,hN2,h4MN,hS,Vv⟩:=zbp hc; subst hW
  exact zuf hq1 hM1 hN1 hM2 hN2 h4MN hA hB hC hLa hLb hS Vv hsq hv hx hy
noncomputable def zaU {q s W ka kb La Lb Lc M N S g1 g2:ℕ} {idxA:zf B ka → ℕ} {idxB:zf B kb → ℕ}
    {isSq:Bool} {res xs ys:List ℕ}
    (hv:zeh q M N g1 g2 res = true)
    (hx:zS q s idxA La res xs) (hy:zS q s idxB Lb res ys)
    (hA:∀ a i,i < La → zi q B idxA a i < 2^zV s)
    (hB:∀ a i,i < Lb → zi q B idxB a i < 2^zV s)
    (hC:∀ a i,i < Lc → zi q B (Vl idxA idxB) a i < 2^zV s)
    (hLa:Lc ≤ La ∨ ∀ a i,La ≤ i → zi q B idxA a i = 0)
    (hLb:Lc ≤ Lb ∨ ∀ a i,Lb ≤ i → zi q B idxB a i = 0)
    (hsq:isSq = true → ys = xs) (hc:F7 q s W M N La Lb Lc S = true) :
    zS q s (Vl idxA idxB) Lc res (Fq W M N S Lc isSq xs ys):=by
  obtain ⟨hq1,_,_,hW,hM1,hN1,hM2,hN2,h4MN,hS,Vv⟩:=zbp hc; subst hW
  exact zud hq1 hM1 hN1 hM2 hN2 h4MN hA hB hC hLa hLb hS Vv hsq hv hx hy
noncomputable def zgB (s c W W2 P3 dWin winC k w Lc qm q0c win:ℕ):Bool :=
  Nat.ble 1 c && Nat.beq W (zV s) && Nat.ble 26 W && Nat.ble W 27 && Nat.beq W2 (2*W) &&
  Nat.ble P3 255268 && Nat.ble (qm/c) (3*P3) && Nat.ble (qm+w) (c*Lc) &&
  Nat.ble winC (2^dWin) && Nat.ble (qm % c+win) (winC*c) && Nat.ble w win && Nat.beq q0c (qm/c)
noncomputable def zM {q s c W W2 b3m1 J7 Uo IG dWin winC IF mq P3 k w Lc qm q0c win:ℕ}
    {idx:zf B k → ℕ} {res cs:List ℕ}
    (hb1:b3m1 = 2^(3*W) - 1) (hb2:J7 = (2^(3*W) - 1)*(2^(3*W) - 1))
    (hm3:Uo = Nat.mul (zm (3*W) P3) (Nat.sub (Nat.shiftLeft 1 W) 1))
    (hmW:IG = mSh W win)
    (hmWC:IF = mSh W winC)
    (hmq:mq = mSh q0c W)
    (YX:∀ a i,i < Lc → zi q B idx a i < 2^zV s)
    (hc:zS q s idx Lc res cs)
    (h:zgB s c W W2 P3 dWin winC k w Lc qm q0c win = true) :
    Zt q s k w (zq c idx) (c*Lc) qm win res
      (zI s c W W2 b3m1 J7 Uo IG dWin IF k w qm mq cs):=by
  unfold zgB at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩:=h
  have hq0:q0c = qm/c:=Nat.eq_of_beq_eq_true h12
  subst hq0
  exact zrs (Nat.le_of_ble_eq_true h1) (Nat.eq_of_beq_eq_true h2)
    (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) (Nat.eq_of_beq_eq_true h5)
    hb1 hb2 hm3 hmW hmWC hmq (Nat.le_of_ble_eq_true h6) (Nat.le_of_ble_eq_true h7)
    (Nat.le_of_ble_eq_true h8) (Nat.le_of_ble_eq_true h9) (Nat.le_of_ble_eq_true h10)
    (Nat.le_of_ble_eq_true h11) YX hc
noncomputable def Ks (W2 ev od k:ℕ):ℕ × ℕ :=
  let q:=Nat.div k 2
  let r:=Nat.mod k 2
  let shQ:=Nat.mul q W2
  let shQ1:=Nat.mul (Nat.add q 1) W2
  if Nat.beq r 0 then
    (if Nat.beq shQ 0 then ev else Nat.shiftRight ev shQ,
     if Nat.beq shQ 0 then od else Nat.shiftRight od shQ)
  else
    (if Nat.beq shQ 0 then od else Nat.shiftRight od shQ,
     Nat.shiftRight ev shQ1)
noncomputable def K0 {W2 N52 k:ℕ} (hk:k ≤ 16)
    (f:ℕ → ℕ) (hf:∀ i < 2*(N52+8),f i < 2^W2) :
    Ks W2
      (word (2^W2) (N52+8) (fun r =>f (2*r)))
      (word (2^W2) (N52+8) (fun r =>f (2*r+1))) k =
      (word (2^W2) (N52+8) (fun r =>if 2*r+k < 2*(N52+8) then f (2*r+k) else 0),
       word (2^W2) (N52+8) (fun r =>if 2*r+1+k < 2*(N52+8) then f (2*r+1+k) else 0)):=by
  have hfe:∀ r < N52+8,f (2*r) < 2^W2:=fun r hr =>hf (2*r) (by omega)
  have hfo:∀ r < N52+8,f (2*r+1) < 2^W2:=fun r hr =>hf (2*r+1) (by omega)
  have hshr_eq (g:ℕ → ℕ) (hg:∀ r < N52+8,g r < 2^W2) (q:ℕ) (hq:q ≤ 8) :
      (if Nat.beq (Nat.mul q W2) 0 then word (2^W2) (N52+8) g
       else Nat.shiftRight (word (2^W2) (N52+8) g) (Nat.mul q W2)) =
      word (2^W2) (N52+8) (fun r =>if r+q < N52+8 then g (r+q) else 0):=by
    by_cases h0:Nat.beq (Nat.mul q W2) 0 = true
    · rw [if_pos h0]
      have hm0:=Nat.eq_of_beq_eq_true h0
      rw [Zh] at hm0
      rcases Nat.mul_eq_zero.mp hm0 with rfl | hW0
      · exact zT fun r hr =>by rw [Nat.add_zero,if_pos hr]
      · subst hW0; simp at hg; exact zT fun r hr =>by
          have h2:∀ t < N52+8,g t = 0:=fun t ht =>by have:=hg t ht; omega
          split_ifs with hs; exact (h2 r hr).trans (h2 _ hs).symm; exact h2 r hr
    · rw [if_neg h0,show Nat.mul q W2 = Nat.mul W2 q from Nat.mul_comm _ _,
        EY g hg,Z9 (by omega:N52+8 - q ≤ N52+8)]
      exact zT fun r _ =>by
        by_cases h:r < N52+8 - q
        · rw [if_pos h,if_pos (by omega),Nat.add_comm]
        · rw [if_neg h,if_neg (by omega)]
  unfold Ks; dsimp only; rw [KH,Kc]
  by_cases hpar:k % 2 = 0
  · rw [show Nat.beq (k % 2) 0 = true from zdU.mpr hpar,if_pos rfl]
    rw [hshr_eq _ hfe (k/2) (by omega),hshr_eq _ hfo (k/2) (by omega)]
    refine Prod.ext (zT fun r _ =>?_) (zT fun r _ =>?_)
    · by_cases h:r+k/2 < N52+8
      · rw [if_pos h,if_pos (by omega),show 2*(r+k/2) = 2*r+k by omega]
      · rw [if_neg h,if_neg (by omega)]
    · by_cases h:r+k/2 < N52+8
      · rw [if_pos h,if_pos (by omega),show 2*(r+k/2)+1 = 2*r+1+k by omega]
      · rw [if_neg h,if_neg (by omega)]
  · have hbn:Nat.beq (k % 2) 0 = false:=Bool.eq_false_iff.mpr (fun h =>hpar (Nat.eq_of_beq_eq_true h))
    rw [hbn,if_neg Bool.false_ne_true]
    rw [hshr_eq _ hfo (k/2) (by omega),
      show Nat.mul (Nat.add (k/2) 1) W2 = Nat.mul W2 (k/2+1) by simp only [Zg,Zh]; ring,
      EY _ hfe,Z9 (by omega:N52+8 - (k/2+1) ≤ N52+8)]
    refine Prod.ext (zT fun r _ =>?_) (zT fun r _ =>?_)
    · by_cases h:r+k/2 < N52+8
      · rw [if_pos h,if_pos (by omega),show 2*(r+k/2)+1 = 2*r+k by omega]
      · rw [if_neg h,if_neg (by omega)]
    · by_cases h:r < N52+8 - (k/2+1)
      · rw [if_pos h,if_pos (by omega),show 2*(k/2+1+r) = 2*r+1+k by omega]
      · rw [if_neg h,if_neg (by omega)]
noncomputable def zcx (W2 ev od:ℕ):ℕ × ℕ :=
  (Nat.shiftLeft ev (Nat.mul 8 W2),Nat.shiftLeft od (Nat.mul 8 W2))
noncomputable def zfV {W2 N52:ℕ} (f:ℕ → ℕ) :
    zcx W2
      (word (2^W2) N52 (fun r =>f (2*r)))
      (word (2^W2) N52 (fun r =>f (2*r+1))) =
      (word (2^W2) (N52+8) (fun r =>if 16 ≤ 2*r then f (2*r - 16) else 0),
       word (2^W2) (N52+8) (fun r =>if 16 ≤ 2*r+1 then f (2*r+1 - 16) else 0)):=by
  unfold zcx
  rw [show Nat.mul 8 W2 = Nat.mul W2 8 from Nat.mul_comm _ _,
      Ft,Ft,show 8+N52 = N52+8 by omega]
  refine Prod.ext (zT fun r _ =>?_) (zT fun r _ =>?_)
  · by_cases h:r < 8
    · rw [if_pos h,if_neg (by omega)]
    · rw [if_neg h,if_pos (by omega),show 2*(r - 8) = 2*r - 16 by omega]
  · by_cases h:r < 8
    · rw [if_pos h,if_neg (by omega)]
    · rw [if_neg h,if_pos (by omega),show 2*(r - 8)+1 = 2*r+1 - 16 by omega]
noncomputable def rOf (s k:ℕ):ℕ :=
  match s with
  | 1 =>0
  | 2 =>k % 2
  | 3 =>0
  | 4 =>match k with | 2 =>2 | 3 =>3 | 4 =>0 | 5 =>1 | 6 =>2 | _ =>3
  | _ =>0
noncomputable def YY (s:ℕ):ℕ:=if s = 3 then J0 - 1 else J0
noncomputable def Qf (s:ℕ) (zr:Bool):ℕ:=210*(if zr then 2*s+rOf s 2 else 2*s - rOf s 2)
noncomputable def Qg (s:ℕ) (zr:Bool):ℕ:=140*(if zr then 3*s - rOf s 3 else 3*s+rOf s 3)
noncomputable def Qh (s w4:ℕ) (zr:Bool):ℕ:=105*(if zr then w4*s+rOf s 4 else w4*s - rOf s 4)
noncomputable def Qi (s w5:ℕ) (zr:Bool):ℕ:=84*(if zr then w5*s - rOf s 5 else w5*s+rOf s 5)
noncomputable def Qj (s w6:ℕ) (zr:Bool):ℕ:=70*(if zr then w6*s+rOf s 6 else w6*s - rOf s 6)
noncomputable def Qk (s w7:ℕ) (zr:Bool):ℕ:=60*(if zr then w7*s - rOf s 7 else w7*s+rOf s 7)
noncomputable def FZ (ZU c2 c3 c4 c5 c6 c7 w2 w3 w4 w5 w6 w7:ℕ):ℕ × ℕ :=
  zb w2 fun w2 =>zb w3 fun w3 =>zb w4 fun w4 =>
  zb w5 fun w5 =>zb w6 fun w6 =>zb w7 fun w7 =>
  zb (Nat.add (Nat.mul w3 140) (Nat.add (Nat.mul w5 84) (Nat.mul w7 60))) fun aPos0 =>
  zb (Nat.add (Nat.mul w2 210) (Nat.add (Nat.mul w4 105) (Nat.mul w6 70))) fun aNeg0 =>
  zb (Nat.sub (Nat.add ZU aPos0) aNeg0) fun d0 =>
  zb (Nat.add (Nat.mul w2 c2) (Nat.add (Nat.mul w3 c3) (Nat.add (Nat.mul w4 c4)
    (Nat.add (Nat.mul w5 c5) (Nat.add (Nat.mul w6 c6) (Nat.mul w7 c7)))))) fun sw =>
  (d0,sw)
noncomputable def za7 {W2 N B0 c2 c3 c4 c5 c6 c7:ℕ} (hW2:0 < W2)
    (f2 f3 f4 f5 f6 f7:ℕ → ℕ)
    (hneg:∀ r < N,210*f2 r+105*f4 r+70*f6 r ≤ B0+(140*f3 r+84*f5 r+60*f7 r)) :
    FZ (Nat.mul (zm W2 N) B0) c2 c3 c4 c5 c6 c7
      (word (2^W2) N f2) (word (2^W2) N f3) (word (2^W2) N f4)
      (word (2^W2) N f5) (word (2^W2) N f6) (word (2^W2) N f7) =
      (word (2^W2) N (fun r =>B0+(140*f3 r+84*f5 r+60*f7 r) - (210*f2 r+105*f4 r+70*f6 r)),
       word (2^W2) N (fun r =>c2*f2 r+c3*f3 r+c4*f4 r+c5*f5 r+c6*f6 r+c7*f7 r)):=by
  unfold FZ
  simp only [bindN_eq,Zg,Zh,ZN,QG W2 N hW2,ZQ]
  have Qo:word (2^W2) N (fun r =>f3 r*140)+(word (2^W2) N (fun r =>f5 r*84)+word (2^W2) N (fun r =>f7 r*60)) =
      word (2^W2) N (fun r =>140*f3 r+84*f5 r+60*f7 r):=by
    rw [Z2,Z2]; exact zT fun r _ =>by ring
  have hnegW:word (2^W2) N (fun r =>f2 r*210)+(word (2^W2) N (fun r =>f4 r*105)+word (2^W2) N (fun r =>f6 r*70)) =
      word (2^W2) N (fun r =>210*f2 r+105*f4 r+70*f6 r):=by
    rw [Z2,Z2]; exact zT fun r _ =>by ring
  have Ug:word (2^W2) N (fun _ =>1*B0) = word (2^W2) N (fun _ =>B0):=zT fun _ _ =>Nat.one_mul _
  rw [Qo,hnegW,Ug,Z2,J4 _ _ _ _ hneg]
  simp only [Z2]
  exact Prod.ext rfl (zT fun r _ =>by ring)
noncomputable def ZR (B0 s Jb u:ℕ):ℕ :=
  ∑ p ∈ range (u+1),B0*(Jb+s*p)
noncomputable def EI {B0 s Jb u:ℕ} (hB0:B0 ≤ 2^35) (hs:s ≤ 4) (hJb:Jb ≤ 1120770) (hu:u < 240640) :
    ZR B0 s Jb u < 2^75:=by
  dsimp only [ZR]
  calc ∑ p ∈ range (u+1),B0*(Jb+s*p)
      ≤ ∑ _p ∈ range (u+1),2^35*(1120770+4*240640):=by
        apply Finset.sum_le_sum; intro p hp
        have hp':=Finset.mem_range.mp hp
        exact Nat.mul_le_mul hB0 (Nat.add_le_add hJb (Nat.mul_le_mul hs (by omega)))
    _ = (u+1)*(2^35*(1120770+4*240640)):=by simp
    _ < 2^75:=lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega:u+1 ≤ 240640)) (by decide +kernel)
noncomputable def zex {s w4 w5 w6 w7 B0 Jb:ℕ} (hs1:1 ≤ s) (hs4:s ≤ 4)
    (hw4:4 ≤ w4) (hw5:5 ≤ w5) (hw6:6 ≤ w6) (hw7:7 ≤ w7)
    (zr:Bool) (p f2 f3 f4 f5 f6 f7:ℕ)
    (hneg:210*f2+105*f4+70*f6 ≤ B0+(140*f3+84*f5+60*f7))
    (hlo:Qf s zr*f2+Qg s zr*f3+Qh s w4 zr*f4 +
           Qi s w5 zr*f5+Qj s w6 zr*f6+Qk s w7 zr*f7 ≤
           (B0+(140*f3+84*f5+60*f7) - (210*f2+105*f4+70*f6))*(Jb+s*p)) :
    let d0:=B0+(140*f3+84*f5+60*f7) - (210*f2+105*f4+70*f6)
    let sw:=Qf s zr*f2+Qg s zr*f3+Qh s w4 zr*f4 +
              Qi s w5 zr*f5+Qj s w6 zr*f6+Qk s w7 zr*f7
    ((if !zr then d0*(Jb+s*p) - sw else d0*(Jb+s*p)+sw:ℕ):ℤ) =
      (B0*(Jb+s*p):ℤ) +
      (140*(((Jb:ℤ) - (rOf s 3:ℤ)+(if zr then (3*s:ℤ) else -(3*s:ℤ))+(s*p:ℤ))*(f3:ℤ)) +
       84*(((Jb:ℤ) - (rOf s 5:ℤ)+(if zr then (w5*s:ℤ) else -(w5*s:ℤ))+(s*p:ℤ))*(f5:ℤ)) +
       60*(((Jb:ℤ) - (rOf s 7:ℤ)+(if zr then (w7*s:ℤ) else -(w7*s:ℤ))+(s*p:ℤ))*(f7:ℤ))) -
      (210*(((Jb:ℤ) - (rOf s 2:ℤ)+(if zr then -(2*s:ℤ) else (2*s:ℤ))+(s*p:ℤ))*(f2:ℤ)) +
       105*(((Jb:ℤ) - (rOf s 4:ℤ)+(if zr then -(w4*s:ℤ) else (w4*s:ℤ))+(s*p:ℤ))*(f4:ℤ)) +
       70*(((Jb:ℤ) - (rOf s 6:ℤ)+(if zr then -(w6*s:ℤ) else (w6*s:ℤ))+(s*p:ℤ))*(f6:ℤ))):=by
  intro d0 sw
  have hd0Z:(d0:ℤ) = (B0:ℤ)+(140*(f3:ℤ)+84*(f5:ℤ)+60*(f7:ℤ)) - (210*(f2:ℤ)+105*(f4:ℤ)+70*(f6:ℤ)):=by
    dsimp only [d0]; rw [Int.ofNat_sub hneg]; push_cast; ring
  have hr_le:rOf s 2 ≤ 2*s ∧ rOf s 3 ≤ 3*s ∧ rOf s 4 ≤ w4*s ∧ rOf s 5 ≤ w5*s ∧ rOf s 6 ≤ w6*s ∧ rOf s 7 ≤ w7*s:=by
    interval_cases s <;> simp only [rOf] <;> omega
  cases zr
  · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte]
    rw [Int.ofNat_sub hlo]; dsimp only [sw,Qf,Qg,Qh,Qi,Qj,Qk]
    simp only [Bool.false_eq_true,↓reduceIte]
    push_cast
    rw [Int.ofNat_sub hr_le.1,Int.ofNat_sub hr_le.2.2.1,Int.ofNat_sub hr_le.2.2.2.2.1,hd0Z]
    push_cast; ring
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    dsimp only [sw,Qf,Qg,Qh,Qi,Qj,Qk]
    simp only [↓reduceIte]
    push_cast
    rw [Int.ofNat_sub hr_le.2.1,Int.ofNat_sub hr_le.2.2.2.1,Int.ofNat_sub hr_le.2.2.2.2.2,hd0Z]
    push_cast; ring
noncomputable def UV (W2 W4 M4 QE s Jb c2 c3 c4 c5 c6 c7:ℕ)
    (ZU YR Kb UG:ℕ) (idxW2:List ℕ)
    (zr:Bool) (Y0:ℕ)
    (e2 o2 e3 o3 e4 o4 e5 o5 e6 o6 e7 o7:ℕ):ℕ × ℕ × ℕ × ℕ :=
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 e2 e3 e4 e5 e6 e7) fun d0E swE =>
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 o2 o3 o4 o5 o6 o7) fun d0O swO =>
  zb (Nat.land d0E YR) fun d0E =>
  zb (Nat.land d0O YR) fun d0O =>
  zb (Nat.land swE YR) fun swE =>
  zb (Nat.land swO YR) fun swO =>
  zb (Fg QE idxW2 d0E) fun tE =>
  zb (Fg QE idxW2 d0O) fun tO =>
  Yq (QO W2 Kb d0E) fun d0 d2 =>
  Yq (QO W2 Kb d0O) fun d1 d3 =>
  Yq (QO W2 Kb swE) fun s0 s2 =>
  Yq (QO W2 Kb swO) fun s1 s3 =>
  Yq (QO W2 Kb tE) fun t0 t2 =>
  Yq (QO W2 Kb tO) fun t1 t3 =>
  let twoS:=Nat.mul 2 s
  let mkDW (J d sw t:ℕ):ℕ :=
    zb (Nat.add (Nat.mul d J) (Nat.mul twoS t)) fun base =>
    if !zr then Nat.sub base sw else Nat.add base sw
  zb (mkDW Jb d0 s0 t0) fun dw0 =>
  zb (mkDW (Nat.add Jb s) d1 s1 t1) fun dw1 =>
  zb (mkDW Jb d2 s2 t2) fun dw2 =>
  zb (mkDW (Nat.add Jb s) d3 s3 t3) fun dw3 =>
  zb (Nat.add (Nat.add dw0 dw1) (Nat.add dw2 dw3)) fun blkSum =>
  zb (Words.prefixW W4 M4 (Nat.add blkSum Y0)) fun p3 =>
  zb (Nat.add (Nat.land (Nat.shiftLeft p3 W4) UG) Y0) fun prev =>
  zb (Nat.add prev dw0) fun p0 =>
  zb (Nat.add p0 dw1) fun p1 =>
  zb (Nat.add p1 dw2) fun p2 =>
  (p0,p1,p2,p3)
set_option maxHeartbeats 1200000 in
noncomputable def zeB {W W2 W4 M4 QE s Jb w4 w5 w6 w7 B0 Y0 ZU Kq Kb UG:ℕ} {idxM:List ℕ}
    (hW1:26 ≤ W) (hW2:W ≤ 27) (I8:W2 = 2*W) (zbT:W4 = 4*W)
    (hs1:1 ≤ s) (hs4:s ≤ 4) (hw4:4 ≤ w4) (hw5:5 ≤ w5) (hw6:6 ≤ w6) (hw7:7 ≤ w7)
    (Eh:1 ≤ M4) (zbO:M4 ≤ 60160) (zE:2*M4 ≤ 2^QE)
    (I9:Y0 < 2^69) (zr:Bool)
    (honesB0:ZU = Nat.mul (zm W2 (2*M4+8)) B0)
    (hmaskN:Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul W2 (2*M4))) 1)
    (hmask2:Kb = Nat.mul (zm W4 M4) (Nat.sub (Nat.shiftLeft 1 W2) 1))
    (hmaskW4:UG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W4 M4)) 1)
    (hidxM:idxM = JG QE W2)
    {f2 f3 f4 f5 f6 f7:ℕ → ℕ}
    (hf_neg:∀ p < 4*M4+16,210*f2 p+105*f4 p+70*f6 p < B0)
    (hf_t:∀ p < 4*M4+16,(2*M4)*(B0+(140*f3 p+84*f5 p+60*f7 p)) < 2^(2*W))
    (hf_sw:∀ p < 4*M4+16,
      Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
      Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p < 2^(2*W))
    (hdw_lo:∀ p < 4*M4,
      Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
      Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p ≤
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(Jb+s*p))
    (hdw_hi:∀ p < 4*M4,
      (B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p))*(Jb+s*p) +
      (Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
       Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p) < 2^60) :
    ∃ pf:ℕ → ℕ,
      UV W2 W4 M4 QE s Jb
        (Qf s zr) (Qg s zr) (Qh s w4 zr) (Qi s w5 zr) (Qj s w6 zr) (Qk s w7 zr)
        ZU Kq Kb UG idxM zr Y0
        (word (2^W2) (2*M4+8) (fun r =>f2 (2*r))) (word (2^W2) (2*M4+8) (fun r =>f2 (2*r+1)))
        (word (2^W2) (2*M4+8) (fun r =>f3 (2*r))) (word (2^W2) (2*M4+8) (fun r =>f3 (2*r+1)))
        (word (2^W2) (2*M4+8) (fun r =>f4 (2*r))) (word (2^W2) (2*M4+8) (fun r =>f4 (2*r+1)))
        (word (2^W2) (2*M4+8) (fun r =>f5 (2*r))) (word (2^W2) (2*M4+8) (fun r =>f5 (2*r+1)))
        (word (2^W2) (2*M4+8) (fun r =>f6 (2*r))) (word (2^W2) (2*M4+8) (fun r =>f6 (2*r+1)))
        (word (2^W2) (2*M4+8) (fun r =>f7 (2*r))) (word (2^W2) (2*M4+8) (fun r =>f7 (2*r+1))) =
        (word (2^W4) M4 (fun m =>pf (4*m)),
         word (2^W4) M4 (fun m =>pf (4*m+1)),
         word (2^W4) M4 (fun m =>pf (4*m+2)),
         word (2^W4) M4 (fun m =>pf (4*m+3))) ∧
      (∀ u < 4*M4,pf u < 2^80) ∧
      (∀ u < 4*M4,
        (pf u:ℤ) = (ZR B0 s Jb u:ℤ)+(Y0:ℤ) +
          (140*(∑ p ∈ range (u+1),((Jb:ℤ) - (rOf s 3:ℤ)+(if zr then (3*s:ℤ) else -(3*s:ℤ))+(s*p:ℤ))*(f3 p:ℤ)) +
           84*(∑ p ∈ range (u+1),((Jb:ℤ) - (rOf s 5:ℤ)+(if zr then (w5*s:ℤ) else -(w5*s:ℤ))+(s*p:ℤ))*(f5 p:ℤ)) +
           60*(∑ p ∈ range (u+1),((Jb:ℤ) - (rOf s 7:ℤ)+(if zr then (w7*s:ℤ) else -(w7*s:ℤ))+(s*p:ℤ))*(f7 p:ℤ))) -
          (210*(∑ p ∈ range (u+1),((Jb:ℤ) - (rOf s 2:ℤ)+(if zr then -(2*s:ℤ) else (2*s:ℤ))+(s*p:ℤ))*(f2 p:ℤ)) +
           105*(∑ p ∈ range (u+1),((Jb:ℤ) - (rOf s 4:ℤ)+(if zr then -(w4*s:ℤ) else (w4*s:ℤ))+(s*p:ℤ))*(f4 p:ℤ)) +
           70*(∑ p ∈ range (u+1),((Jb:ℤ) - (rOf s 6:ℤ)+(if zr then -(w6*s:ℤ) else (w6*s:ℤ))+(s*p:ℤ))*(f6 p:ℤ)))):=by
  subst I8; subst zbT; subst honesB0; subst hmaskN; subst hmask2; subst hmaskW4; subst hidxM
  let d0:ℕ → ℕ:=fun p =>B0+(140*f3 p+84*f5 p+60*f7 p) - (210*f2 p+105*f4 p+70*f6 p)
  let sw:ℕ → ℕ:=fun p =>Qf s zr*f2 p+Qg s zr*f3 p+Qh s w4 zr*f4 p +
                             Qi s w5 zr*f5 p+Qj s w6 zr*f6 p+Qk s w7 zr*f7 p
  let dw:ℕ → ℕ:=fun p =>if !zr then d0 p*(Jb+s*p) - sw p else d0 p*(Jb+s*p)+sw p
  let pf:ℕ → ℕ:=fun u =>Y0 + ∑ p ∈ range (u+1),dw p
  have hd0_lt:∀ p < 4*M4+16,d0 p < 2^(2*W):=fun p hp =>by
    have h1:=hf_t p hp
    have h2:B0+(140*f3 p+84*f5 p+60*f7 p) ≤ (2*M4)*(B0+(140*f3 p+84*f5 p+60*f7 p)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [d0]; omega
  have hdw_lt60:∀ p < 4*M4,dw p < 2^60:=fun p hp =>by
    have h:=hdw_hi p hp; dsimp only [dw,d0,sw] at *; cases zr <;> simp <;> omega
  have hpf_lt80:∀ u < 4*M4,pf u < 2^80:=fun u hu =>by
    have ZM:∑ p ∈ range (u+1),dw p ≤ (u+1)*2^60:=by
      calc _ ≤ ∑ _p ∈ range (u+1),2^60:=Finset.sum_le_sum fun p hp =>(hdw_lt60 p (by have:=Finset.mem_range.mp hp; omega)).le
        _ = (u+1)*2^60:=by simp
    have Vs:2^69+4*60160*2^60 < 2^80:=by decide +kernel
    dsimp only [pf]; exact lt_of_le_of_lt (Nat.add_le_add I9.le (ZM.trans (Nat.mul_le_mul_right _ (by omega:u+1 ≤ 4*60160)))) Vs
  have hpf_ltW4:∀ u < 4*M4,pf u < 2^(4*W):=fun u hu =>
    (hpf_lt80 u hu).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hmask_tr (g:ℕ → ℕ) (hg:∀ r < 2*M4+8,g r < 2^(2*W)) :
      Nat.land (word (2^(2*W)) (2*M4+8) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul (2*W) (2*M4))) 1) =
        word (2^(2*W)) (2*M4) g:=by
    rw [K5 g hg]; exact zT fun r hr =>by rw [if_pos (by omega)]
  have hmulIdx (b:ℕ) (hb:b < 2):Fg QE (JG QE (2*W)) (word (2^(2*W)) (2*M4) (fun r =>d0 (2*r+b))) =
      word (2^(2*W)) (2*M4) (fun r =>r*d0 (2*r+b)):=by
    rw [Z9 zE,zfF (by omega) _ (fun r _ =>by split_ifs with h; exact hd0_lt (2*r+b) (by omega); exact Nat.two_pow_pos _)]
    have hc:word (2^(2*W)) (2^QE) (fun r =>r*(if r < 2*M4 then d0 (2*r+b) else 0)) =
        word (2^(2*W)) (2^QE) (fun r =>if r < 2*M4 then r*d0 (2*r+b) else 0) :=
      zT fun r _ =>by split_ifs <;> simp
    rw [hc,← Z9 zE]
  have ht_lt:∀ r < 2*M4,∀ b < 2,r*d0 (2*r+b) < 2^(2*W):=fun r hr b hb =>by
    have h1:=hf_t (2*r+b) (by omega)
    have h2:d0 (2*r+b) ≤ B0+(140*f3 (2*r+b)+84*f5 (2*r+b)+60*f7 (2*r+b)):=Nat.sub_le _ _
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega:r ≤ 2*M4) h2) h1
  have hmkDW_lane (c:ℕ) (hc:c < 4) :
      let J:=if c % 2 = 0 then Jb else Nat.add Jb s
      let dwW:=(if !zr then Nat.sub (Nat.add (Nat.mul (word (2^(4*W)) M4 (fun m =>d0 (4*m+c))) J)
            (Nat.mul (Nat.mul 2 s) (word (2^(4*W)) M4 (fun m =>(2*m+c/2)*d0 (4*m+c)))))
            (word (2^(4*W)) M4 (fun m =>sw (4*m+c)))
        else Nat.add (Nat.add (Nat.mul (word (2^(4*W)) M4 (fun m =>d0 (4*m+c))) J)
            (Nat.mul (Nat.mul 2 s) (word (2^(4*W)) M4 (fun m =>(2*m+c/2)*d0 (4*m+c)))))
            (word (2^(4*W)) M4 (fun m =>sw (4*m+c))))
      dwW = word (2^(4*W)) M4 (fun m =>dw (4*m+c)):=by
    intro J dwW; dsimp only [dwW]
    have I9:Nat.add (Nat.mul (word (2^(4*W)) M4 (fun m =>d0 (4*m+c))) J)
        (Nat.mul (Nat.mul 2 s) (word (2^(4*W)) M4 (fun m =>(2*m+c/2)*d0 (4*m+c)))) =
        word (2^(4*W)) M4 (fun m =>d0 (4*m+c)*(Jb+s*(4*m+c))):=by
      rw [Zg,Zh,Zh,Zh,Nat.mul_comm (2*s),ZQ,ZQ,Z2]
      refine zT fun m _ =>?_
      dsimp only [J]; interval_cases c <;> simp <;> ring
    rw [I9]
    cases zr
    · simp only [Bool.not_false,↓reduceIte,ZN]
      rw [J4 _ _ _ _ (fun m hm =>hdw_lo (4*m+c) (by omega))]
      exact zT fun m _ =>by dsimp only [dw]; simp only [Bool.not_false,↓reduceIte]; rfl
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Zg,Z2]
      exact zT fun m _ =>by dsimp only [dw]; simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  refine ⟨pf,?_,hpf_lt80,?_⟩
  · unfold UV; simp only [Kg,bindN_eq]
    rw [za7 (by omega) _ _ _ _ _ _ (fun r hr =>by have:=hf_neg (2*r) (by omega); omega),
        za7 (by omega) _ _ _ _ _ _ (fun r hr =>by have:=hf_neg (2*r+1) (by omega); omega)]
    dsimp only
    have hd0E:(fun r =>B0+(140*f3 (2*r)+84*f5 (2*r)+60*f7 (2*r)) - (210*f2 (2*r)+105*f4 (2*r)+70*f6 (2*r))) = fun r =>d0 (2*r):=rfl
    have hd0O:(fun r =>B0+(140*f3 (2*r+1)+84*f5 (2*r+1)+60*f7 (2*r+1)) - (210*f2 (2*r+1)+105*f4 (2*r+1)+70*f6 (2*r+1))) = fun r =>d0 (2*r+1):=rfl
    have hswE:(fun r =>Qf s zr*f2 (2*r)+Qg s zr*f3 (2*r)+Qh s w4 zr*f4 (2*r)+Qi s w5 zr*f5 (2*r)+Qj s w6 zr*f6 (2*r)+Qk s w7 zr*f7 (2*r)) = fun r =>sw (2*r):=rfl
    have hswO:(fun r =>Qf s zr*f2 (2*r+1)+Qg s zr*f3 (2*r+1)+Qh s w4 zr*f4 (2*r+1)+Qi s w5 zr*f5 (2*r+1)+Qj s w6 zr*f6 (2*r+1)+Qk s w7 zr*f7 (2*r+1)) = fun r =>sw (2*r+1):=rfl
    rw [hd0E,hd0O,hswE,hswO]
    rw [hmask_tr _ (fun r hr =>hd0_lt (2*r) (by omega)),hmask_tr _ (fun r hr =>hd0_lt (2*r+1) (by omega)),
        hmask_tr _ (fun r hr =>hf_sw (2*r) (by omega)),hmask_tr _ (fun r hr =>hf_sw (2*r+1) (by omega))]
    have hme:=hmulIdx 0 (by decide); simp only [Nat.add_zero] at hme
    have hmo:=hmulIdx 1 (by decide)
    rw [hme,hmo]
    have hsp:=fun (g:ℕ → ℕ) (hg:∀ r < 2*M4,g r < 2^(2*W)) =>
      ER (W:=2*W) (W2:=4*W) (M:=M4) (by omega) (by omega) rfl g hg
    rw [hsp _ (fun r hr =>hd0_lt (2*r) (by omega)),hsp _ (fun r hr =>hd0_lt (2*r+1) (by omega)),
        hsp _ (fun r hr =>hf_sw (2*r) (by omega)),hsp _ (fun r hr =>hf_sw (2*r+1) (by omega)),
        hsp _ (fun r hr =>by simpa only [Nat.add_zero] using ht_lt r hr 0 (by decide)),hsp _ (fun r hr =>ht_lt r hr 1 (by decide))]
    dsimp only
    have h0:=hmkDW_lane 0 (by decide); have h1:=hmkDW_lane 1 (by decide)
    have h2:=hmkDW_lane 2 (by decide); have h3:=hmkDW_lane 3 (by decide)
    have hr0:∀ r,2*(2*r) = 4*r:=fun r =>by omega
    have hr1:∀ r,2*(2*r)+1 = 4*r+1:=fun r =>by omega
    have hr2:∀ r,2*(2*r+1) = 4*r+2:=fun r =>by omega
    have hr3:∀ r,2*(2*r+1)+1 = 4*r+3:=fun r =>by omega
    simp only [hr3,hr2,hr1,hr0]
    simp only [show (0:ℕ) % 2 = 0 by decide,show (1:ℕ) % 2 = 1 by decide,show (2:ℕ) % 2 = 0 by decide,
      show (3:ℕ) % 2 = 1 by decide,show (0:ℕ)/2 = 0 by decide,show (1:ℕ)/2 = 0 by decide,
      show (2:ℕ)/2 = 1 by decide,show (3:ℕ)/2 = 1 by decide,Nat.add_zero,↓reduceIte,Nat.one_ne_zero,OfNat.ofNat_ne_zero] at h0 h1 h2 h3
    rw [h0,h1,h2,h3]
    simp only [Zg,Z2]
    have hblk_add:Nat.add (word (2^(4*W)) M4 (fun m =>dw (4*m)+dw (4*m+1)+(dw (4*m+2)+dw (4*m+3)))) Y0 =
        word (2^(4*W)) M4 (fun m =>if m = 0 then (dw 0+dw 1+(dw 2+dw 3))+Y0 else dw (4*m)+dw (4*m+1)+(dw (4*m+2)+dw (4*m+3))) :=
      zcJ Eh _ Y0
    have hsum_blk:∀ k,∑ m ∈ range k,(dw (4*m)+dw (4*m+1)+(dw (4*m+2)+dw (4*m+3))) = ∑ p ∈ range (4*k),dw p:=by
      intro k; induction k with
      | zero =>simp
      | succ k ih =>rw [Finset.sum_range_succ,ih,show 4*(k+1) = 4*k+4 by omega,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]; ring
    have hsum_with_base:∀ m < M4,
        ∑ t ∈ range (m+1),(if t = 0 then (dw 0+dw 1+(dw 2+dw 3))+Y0 else dw (4*t)+dw (4*t+1)+(dw (4*t+2)+dw (4*t+3))) =
          pf (4*m+3):=by
      intro m hm
      rw [show m+1 = 1+m by omega,Finset.sum_range_add,Finset.sum_range_one,if_pos rfl]
      have hrest:∑ x ∈ range m,(if 1+x = 0 then (dw 0+dw 1+(dw 2+dw 3))+Y0 else dw (4*(1+x))+dw (4*(1+x)+1)+(dw (4*(1+x)+2)+dw (4*(1+x)+3))) =
          ∑ x ∈ range m,(dw (4*(1+x))+dw (4*(1+x)+1)+(dw (4*(1+x)+2)+dw (4*(1+x)+3))) :=
        Finset.sum_congr rfl fun x _ =>by rw [if_neg (by omega)]
      rw [hrest]
      have hfull:=hsum_blk (m+1)
      rw [show m+1 = 1+m by omega,Finset.sum_range_add,Finset.sum_range_one] at hfull
      dsimp only [pf]; rw [show 4*m+3+1 = 4*(1+m) by omega,← hfull]; ring
    have Fd:∑ t ∈ range M4,(if t = 0 then (dw 0+dw 1+(dw 2+dw 3))+Y0 else dw (4*t)+dw (4*t+1)+(dw (4*t+2)+dw (4*t+3))) < 2^(4*W) - 1:=by
      rw [show M4 = (M4 - 1)+1 by omega,hsum_with_base (M4 - 1) (by omega)]
      have h1:=hpf_lt80 (4*(M4 - 1)+3) (by omega)
      have h2:2^80 < 2^(4*26) - 1:=by decide +kernel
      have h3:2^(4*26) - 1 ≤ 2^(4*W) - 1:=Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
      omega
    have hp3W:Words.prefixW (4*W) M4
        (word (2^(4*W)) M4 (fun m =>dw (4*m)+dw (4*m+1)+(dw (4*m+2)+dw (4*m+3)))+Y0) =
        word (2^(4*W)) M4 (fun m =>pf (4*m+3)):=by
      rw [← Zg,hblk_add,zaZ (by omega) _ Fd]; exact zT fun m hm =>hsum_with_base m hm
    rw [hp3W]
    have hprevW:Nat.land (Nat.shiftLeft (word (2^(4*W)) M4 (fun m =>pf (4*m+3))) (4*W))
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul (4*W) M4)) 1)+Y0 =
        word (2^(4*W)) M4 (fun m =>if m = 0 then Y0 else pf (4*(m - 1)+3)):=by
      have hsh1:Nat.shiftLeft (word (2^(4*W)) M4 (fun m =>pf (4*m+3))) (4*W) =
          word (2^(4*W)) (1+M4) (fun m =>if m < 1 then 0 else pf (4*(m - 1)+3)):=by
        simpa only [Zh,Nat.mul_one] using Ft (w:=4*W) (L:=M4) (k:=1) (fun m =>pf (4*m+3))
      rw [hsh1,K5 _ (fun m hm =>by split_ifs with h; exact Nat.two_pow_pos _; exact hpf_ltW4 _ (by omega)),
        ← Zg,zcJ Eh]
      refine zT fun m hm =>by by_cases h0:m = 0; subst h0; simp [show 0 < 1+M4 by omega]; rw [if_neg h0,if_pos (by omega),if_neg (by omega),if_neg h0]
    rw [hprevW]
    have hstep0:∀ m < M4,(if m = 0 then Y0 else pf (4*(m - 1)+3))+dw (4*m) = pf (4*m):=fun m hm =>by
      dsimp only [pf]; by_cases h0:m = 0; subst h0; simp; rw [if_neg h0,show 4*(m - 1)+3+1 = 4*m by omega,Finset.sum_range_succ]; ring
    have hstep1:∀ m < M4,pf (4*m)+dw (4*m+1) = pf (4*m+1):=fun m _ =>by dsimp only [pf]; rw [Finset.sum_range_succ (n:=4*m+1)]; ring
    have hstep2:∀ m < M4,pf (4*m+1)+dw (4*m+2) = pf (4*m+2):=fun m _ =>by dsimp only [pf]; rw [Finset.sum_range_succ (n:=4*m+2)]; ring
    rw [Z2,zT hstep0,Z2,zT hstep1,Z2,zT hstep2]
  · intro u hu
    dsimp only [pf,ZR]; push_cast
    have hterm:∀ p ∈ range (u+1),(dw p:ℤ) =
        (B0:ℤ)*((Jb:ℤ)+(s:ℤ)*(p:ℤ)) +
        (140*(((Jb:ℤ) - (rOf s 3:ℤ)+(if zr then (3*s:ℤ) else -(3*s:ℤ))+(s*p:ℤ))*(f3 p:ℤ)) +
         84*(((Jb:ℤ) - (rOf s 5:ℤ)+(if zr then (w5*s:ℤ) else -(w5*s:ℤ))+(s*p:ℤ))*(f5 p:ℤ)) +
         60*(((Jb:ℤ) - (rOf s 7:ℤ)+(if zr then (w7*s:ℤ) else -(w7*s:ℤ))+(s*p:ℤ))*(f7 p:ℤ))) -
        (210*(((Jb:ℤ) - (rOf s 2:ℤ)+(if zr then -(2*s:ℤ) else (2*s:ℤ))+(s*p:ℤ))*(f2 p:ℤ)) +
         105*(((Jb:ℤ) - (rOf s 4:ℤ)+(if zr then -(w4*s:ℤ) else (w4*s:ℤ))+(s*p:ℤ))*(f4 p:ℤ)) +
         70*(((Jb:ℤ) - (rOf s 6:ℤ)+(if zr then -(w6*s:ℤ) else (w6*s:ℤ))+(s*p:ℤ))*(f6 p:ℤ))):=fun p hp =>by
      have hp':p < 4*M4:=by have:=Finset.mem_range.mp hp; omega
      have h:=zex (B0:=B0) hs1 hs4 hw4 hw5 hw6 hw7 zr p (f2 p) (f3 p) (f4 p) (f5 p) (f6 p) (f7 p)
        (by have:=hf_neg p (by omega); omega) (hdw_lo p hp')
      dsimp only [dw,d0,sw] at h ⊢; push_cast at h ⊢; linarith only [h]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
noncomputable def zbA {W W2 W4 M4 QE s Jb B0 ZU Kq Kb UG:ℕ} {idxM:List ℕ}
    (hW1:26 ≤ W) (hW2:W ≤ 27) (I8:W2 = 2*W) (zbT:W4 = 4*W)
    (hs1:1 ≤ s) (hs4:s ≤ 4)
    (Eh:1 ≤ M4) (zbO:M4 ≤ 60160) (zE:2*M4 ≤ 2^QE)
    (zbI:0 < B0) (zbJ:(2*M4)*B0 < 2^(2*W))
    (zbH:B0*(Jb+s*(4*M4)) < 2^60)
    (honesB0:ZU = Nat.mul (zm W2 (2*M4+8)) B0)
    (hmaskN:Kq = Nat.sub (Nat.shiftLeft 1 (Nat.mul W2 (2*M4))) 1)
    (hmask2:Kb = Nat.mul (zm W4 M4) (Nat.sub (Nat.shiftLeft 1 W2) 1))
    (hmaskW4:UG = Nat.sub (Nat.shiftLeft 1 (Nat.mul W4 M4)) 1)
    (hidxM:idxM = JG QE W2) :
    UV W2 W4 M4 QE s Jb
      (Qf s false) (Qg s false) (Qh s 4 false) (Qi s 5 false) (Qj s 6 false) (Qk s 7 false)
      ZU Kq Kb UG idxM false 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      (word (2^W4) M4 (fun m =>ZR B0 s Jb (4*m)),
       word (2^W4) M4 (fun m =>ZR B0 s Jb (4*m+1)),
       word (2^W4) M4 (fun m =>ZR B0 s Jb (4*m+2)),
       word (2^W4) M4 (fun m =>ZR B0 s Jb (4*m+3))):=by
  have JD:(0:ℕ) = word (2^W2) (2*M4+8) (fun _ =>0):=by simp [word]
  obtain ⟨pf,hpfW,_,hpfZ⟩:=zeB (W:=W) (W2:=W2) (W4:=W4) (M4:=M4) (QE:=QE) (s:=s)
    (Jb:=Jb) (w4:=4) (w5:=5) (w6:=6) (w7:=7) (B0:=B0) (Y0:=0)
    hW1 hW2 I8 zbT hs1 hs4 le_rfl le_rfl le_rfl le_rfl Eh zbO zE (by decide +kernel) false
    honesB0 hmaskN hmask2 hmaskW4 hidxM
    (f2:=fun _ =>0) (f3:=fun _ =>0) (f4:=fun _ =>0) (f5:=fun _ =>0) (f6:=fun _ =>0) (f7:=fun _ =>0)
    (fun _ _ =>by simpa using zbI) (fun _ _ =>by simpa using zbJ) (fun _ _ =>by simp)
    (fun _ _ =>by simp) (fun p hp =>by
      simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left B0 (Nat.add_le_add_left (Nat.mul_le_mul_left s hp.le) Jb)) zbH)
  rw [← JD] at hpfW
  have hpf_eq:∀ u < 4*M4,pf u = ZR B0 s Jb u:=fun u hu =>by have hz:=hpfZ u hu; simp at hz; exact_mod_cast hz
  rw [hpfW]
  exact Prod.ext (zT fun m hm =>hpf_eq _ (by omega))
    (Prod.ext (zT fun m hm =>hpf_eq _ (by omega))
      (Prod.ext (zT fun m hm =>hpf_eq _ (by omega))
        (zT fun m hm =>hpf_eq _ (by omega))))
noncomputable def FF (Jb c2 c3 c4 c5 c6 c7:ℕ)
    (ZU YR Qs QL:ℕ) (Vw:List ℕ)
    (zr:Bool) (Y0:ℕ)
    (e2 o2 e3 o3 e4 o4 e5 o5 e6 o6 e7 o7:ℕ):ℕ × ℕ :=
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 e2 e3 e4 e5 e6 e7) fun d0E swE =>
  Yq (FZ ZU c2 c3 c4 c5 c6 c7 o2 o3 o4 o5 o6 o7) fun d0O swO =>
  zb (Nat.land d0E YR) fun dE =>
  zb (Nat.land (Nat.shiftLeft d0O 52) YR) fun dO =>
  zb (Nat.land swE YR) fun sE =>
  zb (Nat.land (Nat.shiftLeft swO 52) YR) fun sO =>
  zb (Nat.add dE dO) fun dSum =>
  zb (Nat.add sE sO) fun swSum =>
  zb (Fg 17 Vw dSum) fun t =>
  Yq (QO 52 Qs dSum) fun ds0 ds1 =>
  Yq (QO 52 Qs dE) fun de0 de1 =>
  Yq (QO 52 Qs swSum) fun sw0 sw1 =>
  Yq (QO 52 Qs t) fun t0 t1 =>
  let jm1:=Nat.sub Jb 1
  let mkPair (ds de sw tt:ℕ):ℕ :=
    zb (Nat.add (Nat.add (Nat.mul ds jm1) de) (Nat.mul 2 tt)) fun base =>
    if !zr then Nat.sub base sw else Nat.add base sw
  zb (mkPair ds0 de0 sw0 t0) fun dw0 =>
  zb (mkPair ds1 de1 sw1 t1) fun dw1 =>
  zb (Nat.add dw0 dw1) fun blkSum =>
  zb (Words.prefixW 104 60160 (Nat.add blkSum Y0)) fun p2 =>
  zb (Nat.add (Nat.land (Nat.shiftLeft p2 104) QL) Y0) fun prev =>
  zb (Nat.add prev dw0) fun p0 =>
  (p0,p2)

end GridCheck

end B6f45

end
