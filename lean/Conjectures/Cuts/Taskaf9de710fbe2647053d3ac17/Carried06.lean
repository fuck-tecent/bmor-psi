import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried05a

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace WheelSheets
open Finset Words LogShort ShiftPack FastMoeb
abbrev cap:ℕ:=262144
noncomputable def zea (s n p:ℕ):ℕ :=
  if p = 0 then 0 else
  let first:=(p - s % p) % p
  if n ≤ first then 0 else
  let cnt:=(n - 1 - first)/p+1
  Nat.shiftLeft (zm (Nat.mul 8 p) cnt) (Nat.mul 8 first)
noncomputable def zml {s n p i:ℕ} (hp:0 < p) (hi:i < n) :
    (zea s n p).testBit (8*i) = decide ((s+i) % p = 0):=by
  unfold zea
  rw [if_neg hp.ne']
  set first:=(p - s % p) % p
  have hfirst_lt:first < p:=Nat.mod_lt _ hp
  have hdiv_iff:(s+i) % p = 0 ↔ i % p = first:=by
    have hsp:s % p < p:=Nat.mod_lt s hp
    have hip:i % p < p:=Nat.mod_lt i hp
    rw [Nat.add_mod]
    by_cases hs0:s % p = 0
    · have hf0:first = 0:=by dsimp [first]; rw [hs0,Nat.sub_zero,Nat.mod_self]
      rw [hs0,Nat.zero_add,Nat.mod_eq_of_lt hip,hf0]
    · have hf:first = p - s % p:=by
        dsimp [first]; exact Nat.mod_eq_of_lt (by omega)
      rw [hf]
      constructor
      · intro h0
        have hlt2:s % p+i % p < 2*p:=by omega
        have hge:p ≤ s % p+i % p:=by
          by_contra! hlt
          rw [Nat.mod_eq_of_lt hlt] at h0; omega
        have:(s % p+i % p) % p = s % p+i % p - p:=by
          conv_lhs =>rw [show s % p+i % p = (s % p+i % p - p)+p by omega]
          rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        omega
      · intro heq
        rw [heq,show s % p+(p - s % p) = p by omega,Nat.mod_self]
  by_cases hle:n ≤ first
  · rw [if_pos hle,Nat.zero_testBit]
    have:i < first:=by omega
    have hne:i % p ≠ first:=by rw [Nat.mod_eq_of_lt (lt_trans this hfirst_lt)]; omega
    exact (decide_eq_false (fun h =>hne (hdiv_iff.mp h))).symm
  · rw [if_neg hle]
    set cnt:=(n - 1 - first)/p+1
    simp only [Zh,ZP]
    rw [QG (8*p) cnt (by omega),Nat.testBit_shiftLeft]
    by_cases hfi:first ≤ i
    · have hge:8*first ≤ 8*i:=by omega
      have Qm:8*i - 8*first = 8*(i - first):=by omega
      rw [decide_eq_true hge,Bool.true_and,Qm,QI (by omega:0 < 8*p) _ (fun _ _ =>Nat.one_lt_two_pow (by omega))]
      have hdiv_lt:(8*(i - first))/(8*p) < cnt:=by
        have h1:(8*(i - first))/(8*p) = (i - first)/p:=Nat.mul_div_mul_left _ _ (by decide)
        rw [h1]
        have h2:(i - first)/p ≤ (n - 1 - first)/p:=Nat.div_le_div_right (by omega)
        dsimp [cnt]; omega
      rw [decide_eq_true hdiv_lt,Bool.true_and]
      have hmod_eq:(8*(i - first)) % (8*p) = 8*((i - first) % p):=Nat.mul_mod_mul_left 8 (i - first) p
      rw [hmod_eq]
      have hbit1:∀ m,(1:ℕ).testBit m = decide (m = 0):=fun m =>by
        cases m with
        | zero =>rfl
        | succ k =>simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]
      rw [hbit1]
      have hiff2:8*((i - first) % p) = 0 ↔ (s+i) % p = 0:=by
        rw [hdiv_iff]
        constructor
        · intro h0
          have hm0:(i - first) % p = 0:=by omega
          have hdm:=Nat.div_add_mod (i - first) p
          rw [hm0,Nat.add_zero] at hdm
          have:i = first+p*((i - first)/p):=by omega
          rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hfirst_lt]
        · intro heq
          have hdm:=Nat.div_add_mod i p
          rw [heq] at hdm
          have:i - first = p*(i/p):=by omega
          rw [this,Nat.mul_mod_right]
      by_cases h:(s+i) % p = 0
      · rw [decide_eq_true h,decide_eq_true (hiff2.mpr h)]
      · rw [decide_eq_false h,decide_eq_false (fun hc =>h (hiff2.mp hc))]
    · have hlt:¬ 8*first ≤ 8*i:=by omega
      rw [decide_eq_false hlt,Bool.false_and]
      have hne:i % p ≠ first:=by rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact (decide_eq_false (fun h =>hne (hdiv_iff.mp h))).symm
noncomputable def zdV (a b:ℕ):Nat.lor a b = a ||| b:=rfl
noncomputable def zdW (a b:ℕ):Nat.xor a b = a ^^^ b:=rfl
noncomputable def zc5 (ps:List ℕ) (s n:ℕ):ℕ :=
  zb (zm 8 n) fun a =>
  zb (ps.foldl (fun x p =>Nat.lor x (zea s n p)) 0) fun h =>
  Nat.xor a (Nat.land a h)
noncomputable def passes (ps:List ℕ) (v:ℕ):Bool:=ps.all (fun p =>decide (v % p ≠ 0))
noncomputable def Z1 (s n:ℕ):ℕ:=zc5 W11 s n
noncomputable def zmk (n j:ℕ) :
    (zm 8 n).testBit j = decide (j/8 < n ∧ j % 8 = 0):=by
  rw [QG 8 n (by decide),QI (by decide) _ (fun _ _ =>by decide)]
  have hbit1:∀ m,(1:ℕ).testBit m = decide (m = 0):=fun m =>by
    cases m with
    | zero =>rfl
    | succ k =>simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]
  rw [hbit1]
  by_cases h1:j/8 < n <;> by_cases h2:j % 8 = 0 <;> simp [h1,h2]
noncomputable def zqb (l:List ℕ) (pos:∀ p ∈ l,0 < p) (s n i:ℕ) (hi:i < n) (a:ℕ) :
    (l.foldl (fun x p =>Nat.lor x (zea s n p)) a).testBit (8*i) =
      (a.testBit (8*i) || l.any (fun p =>decide ((s+i) % p = 0))):=by
  induction l generalizing a with
  | nil =>simp
  | cons p l ih =>
    rw [List.foldl_cons,List.any_cons,ih (fun t ht =>pos t (List.mem_cons_of_mem _ ht)),
      zdV,Nat.testBit_or,zml (pos p List.mem_cons_self) hi,Bool.or_assoc]
noncomputable def zrl (l:List ℕ) (v:ℕ) :
    (!l.any (fun p =>decide (v % p = 0))) = passes l v:=by
  induction l with
  | nil =>rfl
  | cons p l ih =>
    change (!(decide (v % p = 0) || l.any _)) = (decide (v % p ≠ 0) && passes l v)
    rw [Bool.not_or,ih]
    by_cases h:v % p = 0 <;> simp [h]
noncomputable def zer (l:List ℕ) (pos:∀ p ∈ l,0 < p) (s n j:ℕ) :
    (zc5 l s n).testBit j = (decide (j/8 < n ∧ j % 8 = 0) && passes l (s+j/8)):=by
  unfold zc5
  simp only [bindN_eq,zdW,Qy]
  rw [Nat.testBit_xor,Nat.testBit_and,zmk]
  by_cases h:j/8 < n ∧ j % 8 = 0
  · have eq:8*(j/8) = j:=by omega
    have yes:=zqb l pos s n (j/8) h.1 0
    rw [eq] at yes
    simp only [zdV] at yes
    simp [h,yes,zrl]
  · simp [h]
noncomputable def zrw (v:ℕ):passes W11 v = decide (v.Coprime zh):=by
  have Pw:W11.prod = zh:=by decide +kernel
  have hpr:∀ p ∈ W11,p.Prime:=by decide
  apply Bool.eq_iff_iff.mpr
  simp only [passes,List.all_eq_true,decide_eq_true_eq]
  rw [← Pw,Nat.coprime_list_prod_right_iff]
  refine ⟨fun h p hp =>?_,fun h p hp =>?_⟩
  · exact (Nat.Prime.coprime_iff_not_dvd (hpr p hp)).mpr (fun hd =>h p hp (Nat.mod_eq_zero_of_dvd hd)) |>.symm
  · intro h0
    exact (Nat.Prime.coprime_iff_not_dvd (hpr p hp)).mp (h p hp).symm (Nat.dvd_of_mod_eq_zero h0)
noncomputable def zd7 (s n:ℕ) :
    Z1 s n = word (2^8) n (fun i =>if (s+i).Coprime zh then 1 else 0):=by
  have Qo:∀ p ∈ W11,0 < p:=by decide
  have YX:∀ i < n,(if (s+i).Coprime zh then 1 else 0) < 2^8:=fun i _ =>by split_ifs <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [Z1,zer W11 Qo,zrw,QI (by decide) _ YX]
  by_cases h1:j/8 < n
  · by_cases h2:j % 8 = 0
    · rw [decide_eq_true ⟨h1,h2⟩,decide_eq_true h1,Bool.true_and,Bool.true_and,h2]
      by_cases hc:(s+j/8).Coprime zh
      · rw [decide_eq_true hc,if_pos hc]; rfl
      · rw [decide_eq_false hc,if_neg hc]; rfl
    · rw [decide_eq_false (fun h =>h2 h.2),Bool.false_and,decide_eq_true h1,Bool.true_and]
      symm; split_ifs
      · cases hm:j % 8 with
        | zero =>exact absurd hm h2
        | succ k =>simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]
      · exact Nat.zero_testBit _
  · rw [decide_eq_false (fun h =>h1 h.1),decide_eq_false h1,Bool.false_and,Bool.false_and]
noncomputable def za6 (s l r:ℕ) :
    Z1 s (l+r) % 2^(8*l) = Z1 s l ∧
    Z1 s (l+r) >>> (8*l) = Z1 (s+l) r:=by
  rw [zd7,zd7,zd7,Words.split (2^8) l r]
  have YX:∀ i < l,(if (s+i).Coprime zh then 1 else 0) < 2^8:=fun i _ =>by split_ifs <;> decide
  have hlo:=QD (2^8) l _ (by decide) YX
  have VD:2^(8*l) = (2^8)^l:=by rw [pow_mul]
  rw [VD,Nat.shiftRight_eq_div_pow,VD]
  refine ⟨?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hlo,Nat.zero_add]
    apply sum_congr rfl; intro i _; dsimp only; rw [Nat.add_assoc]
noncomputable def mask (l:List ℕ):ℕ:=zc5 l 0 (cap+l.prod)
noncomputable def zcr (a p s n:ℕ):ℕ :=
  zb (Nat.mod s p) fun o =>
  Nat.shiftRight (Nat.land a (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 (Nat.add o n))) 1)) (Nat.mul 8 o)
noncomputable def zry (l:List ℕ) (s i:ℕ):passes l (s % l.prod+i) = passes l (s+i):=by
  unfold passes
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'; intro p; apply forall_congr'; intro hp
  have h:s % l.prod % p = s % p:=Nat.mod_mod_of_dvd _ (List.dvd_prod hp)
  rw [Nat.add_mod _ i p,h,← Nat.add_mod]
noncomputable def zfQ (l:List ℕ) (pos:∀ p ∈ l,0 < p) (pp:0 < l.prod)
    (s n j:ℕ) (hn:n ≤ cap) :
    (zcr (mask l) l.prod s n).testBit j =
      (decide (j/8 < n ∧ j % 8 = 0) && passes l (s+j/8)):=by
  let o:=s % l.prod
  have ho:o < l.prod:=Nat.mod_lt _ pp
  have hd:(8*o+j)/8 = o+j/8:=by omega
  have hm:(8*o+j) % 8 = j % 8:=by omega
  unfold zcr
  simp only [bindN_eq,Zg,ZN,Zh,Kc,ZP,Qv,Qy]
  rw [Nat.testBit_shiftRight,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow]
  change (_ && (mask l).testBit (8*o+j)) = _
  rw [mask,zer l pos,hd,hm,Nat.zero_add,zry l s]
  by_cases h:j/8 < n
  · have a:8*o+j < 8*(o+n):=by omega
    have b:o+j/8 < cap+l.prod:=by omega
    simp [h,a,b,o]
  · have a:¬ 8*o+j < 8*(o+n):=by omega
    simp [h,a,o]
abbrev g1:List ℕ:=[31,29,23]
abbrev g2:List ℕ:=[19,17,13]
abbrev g3:List ℕ:=[11,7,5,3,2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def a1:{z:ℕ // z = mask g1}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def a2:{z:ℕ // z = mask g2}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def a3:{z:ℕ // z = mask g3}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def segment (s n:ℕ):ℕ :=
  if Nat.ble n cap then
    Nat.land (Nat.land (zcr a1.val 20677 s n) (zcr a2.val 4199 s n)) (zcr a3.val 2310 s n)
  else Z1 s n
noncomputable def segment_eq (s n:ℕ):segment s n = Z1 s n:=by
  unfold segment
  by_cases hn:n ≤ cap
  · rw [if_pos (Nat.ble_eq.mpr hn)]
    have p1:∀ p ∈ g1,0 < p:=by decide
    have p2:∀ p ∈ g2,0 < p:=by decide
    have p3:∀ p ∈ g3,0 < p:=by decide
    have pa:∀ p ∈ W11,0 < p:=by decide
    have h1:g1.prod = 20677:=by decide
    have h2:g2.prod = 4199:=by decide
    have h3:g3.prod = 2310:=by decide
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Qy,Nat.testBit_and,a1.property,a2.property,a3.property,← h1,← h2,← h3,
      zfQ g1 p1 (by decide) _ _ _ hn,zfQ g2 p2 (by decide) _ _ _ hn,
      zfQ g3 p3 (by decide) _ _ _ hn,Z1,zer W11 pa]
    have zbY:passes W11 (s+j/8) = (passes g1 (s+j/8) && passes g2 (s+j/8) && passes g3 (s+j/8)):=by
      apply Bool.eq_iff_iff.mpr
      simp only [passes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      constructor
      · intro h; refine ⟨⟨fun p hp =>h p ?_,fun p hp =>h p ?_⟩,fun p hp =>h p ?_⟩
        all_goals (fin_cases hp <;> decide)
      · rintro ⟨⟨h1',h2'⟩,h3'⟩ p hp
        simp only [W11,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3' 2 (by decide)
        · exact h3' 3 (by decide)
        · exact h3' 5 (by decide)
        · exact h3' 7 (by decide)
        · exact h3' 11 (by decide)
        · exact h2' 13 (by decide)
        · exact h2' 17 (by decide)
        · exact h2' 19 (by decide)
        · exact h1' 23 (by decide)
        · exact h1' 29 (by decide)
        · exact h1' 31 (by decide)
    rw [zbY]
    cases decide (j/8 < n ∧ j % 8 = 0) <;> simp
  · have hbf:Nat.ble n cap = false:=Bool.eq_false_iff.mpr (fun h =>hn (Nat.le_of_ble_eq_true h))
    rw [hbf,if_neg Bool.false_ne_true]
end WheelSheets
end
section
namespace FoldCore
open Finset Words Edges Tiles TilesChecked IntegerBin LogShort AtomTuples BinTransfer CoarseShort Center ShiftPack WheelSheets
noncomputable def Ua (q s L r:ℕ):ℕ :=
  ((range L).filter (fun i =>(s+i).Coprime zh ∧ (s+i) % q = r)).card
noncomputable def zn (q s z:ℕ):ℕ :=
  Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s q))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1)
noncomputable def cellCount_le (q s L r:ℕ) (hq:0 < q):Ua q s L r ≤ L/q+1:=by
  unfold Ua
  set S:=(range L).filter (fun i =>(s+i).Coprime zh ∧ (s+i) % q = r)
  have hinj:Set.InjOn (fun i =>i/q) S:=by
    intro i hi j hj heq
    have hi':=(mem_filter.mp hi).2.2
    have hj':=(mem_filter.mp hj).2.2
    have hmod_eq:i % q = j % q:=by
      have h1:(s % q+i % q) % q = (s % q+j % q) % q:=by
        rw [← Nat.add_mod,← Nat.add_mod,hi',hj']
      have hs:=Nat.mod_lt s hq; have him:=Nat.mod_lt i hq; have hjm:=Nat.mod_lt j hq
      have hmod_add (x:ℕ) (hx:x < q):(s % q+x) % q = if s % q+x < q then s % q+x else s % q+x - q:=by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have Qm:s % q+x - q < q:=by omega
          have heq':s % q+x = (s % q+x - q)+q:=by omega
          conv_lhs =>rw [heq']
          rw [Nat.add_mod_right,Nat.mod_eq_of_lt Qm]
      rw [hmod_add (i % q) him,hmod_add (j % q) hjm] at h1
      split_ifs at h1 <;> omega
    have hdi:=Nat.div_add_mod i q
    have hdj:=Nat.div_add_mod j q
    dsimp only at heq
    rw [← hdi,← hdj,heq,hmod_eq]
  have hmaps:Set.MapsTo (fun i =>i/q) S (range (L/q+1)):=by
    intro i hi
    have hlt:=mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn (fun i =>i/q) hmaps hinj
noncomputable def znM {q s L:ℕ} (hq:0 < q) (hL:L/q+1 ≤ 254) :
    zn q s (Z1 s L) = word (2^8) q (Ua q s L):=by
  unfold zn
  simp only [ZN,Zh,Kc,ZP,Nat.one_shiftLeft]
  set M:=2^(8*q) - 1
  have zfd:2^(8*q) = (2^8)^q:=by rw [pow_mul]
  have zfc:0 < M:=by dsimp [M]; rw [zfd]; exact Nat.sub_pos_of_lt (Nat.one_lt_pow hq.ne' (by decide))
  have hpow_mod:(2^8)^q ≡ 1 [MOD M]:=by
    have h1:(2^8)^q = M+1:=by
      dsimp [M]; rw [zfd]
      exact (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm
    rw [h1,Nat.ModEq,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
  have hexp_mod:∀ k,(2^8)^k ≡ (2^8)^(k % q) [MOD M]:=fun k =>by
    have hdm:=Nat.div_add_mod k q
    conv_lhs =>rw [← hdm,pow_add,pow_mul]
    have hqpow:((2^8)^q)^(k/q) ≡ 1 [MOD M]:=by
      simpa only [one_pow] using hpow_mod.pow (k/q)
    simpa only [Nat.one_mul] using hqpow.mul_right ((2^8)^(k % q))
  have Ye:(Z1 s L <<< (8*(s % q))) ≡ word (2^8) q (Ua q s L) [MOD M]:=by
    rw [zd7,Nat.shiftLeft_eq,pow_mul]
    unfold word
    rw [Finset.sum_mul]
    have hsum_mod:(∑ i ∈ range L,(if (s+i).Coprime zh then 1 else 0)*(2^8)^i*(2^8)^(s % q)) ≡
        (∑ i ∈ range L,(if (s+i).Coprime zh then 1 else 0)*(2^8)^((s+i) % q)) [MOD M]:=by
      induction (range L) using Finset.induction with
      | empty =>simp [Nat.ModEq]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha,Finset.sum_insert ha]
        apply Nat.ModEq.add _ ih
        rw [Nat.mul_assoc,← pow_add]
        have hrem:(a+s % q) % q = (s+a) % q:=by
          rw [Nat.add_comm a,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
        have he:=hexp_mod (a+s % q)
        rw [hrem] at he
        exact he.mul_left _
    refine hsum_mod.trans ?_
    have hgroup:(∑ i ∈ range L,(if (s+i).Coprime zh then 1 else 0)*(2^8)^((s+i) % q)) =
        ∑ r ∈ range q,Ua q s L r*(2^8)^r:=by
      have hsplit:∀ i ∈ range L,
          (if (s+i).Coprime zh then 1 else 0)*(2^8)^((s+i) % q) =
          ∑ r ∈ range q,(if (s+i).Coprime zh ∧ (s+i) % q = r then 1 else 0)*(2^8)^r:=by
        intro i _
        have hlt:(s+i) % q < q:=Nat.mod_lt _ hq
        rw [Finset.sum_eq_single ((s+i) % q)]
        · by_cases hc:(s+i).Coprime zh <;> simp [hc]
        · intro r _ hne; simp [Ne.symm hne]
        · intro hnm; exact absurd (mem_range.mpr hlt) hnm
      rw [Finset.sum_congr rfl hsplit,Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [← Finset.sum_mul]
      refine congrArg (· * (2^8)^r) ?_
      unfold Ua
      rw [Finset.card_filter]
    rw [hgroup]
  have hlt:word (2^8) q (Ua q s L) < M:=by
    have hle:word (2^8) q (Ua q s L) ≤ 254*word (2^8) q (fun _ =>1):=by
      rw [zgd]
      apply Finset.sum_le_sum; intro r _
      have hc:Ua q s L r ≤ 254:=(cellCount_le q s L r hq).trans hL
      exact Nat.mul_le_mul_right _ (by simpa only [Nat.mul_one] using hc)
    have hrep:word (2^8) q (fun _ =>1)*255 = M:=by
      dsimp [M]; rw [zfd]
      exact zcs 8 q (by decide)
    have hpos1:1 ≤ word (2^8) q (fun _ =>1):=by
      have h0:0 ∈ range q:=mem_range.mpr hq
      have:=Finset.single_le_sum (f:=fun i =>1*(2^8)^i) (fun _ _ =>Nat.zero_le _) h0
      simpa [word] using this
    omega
  rw [Nat.ModEq] at Ye
  rw [Ye,Nat.mod_eq_of_lt hlt]
noncomputable def eRaw (j:ℕ):ℕ:=min B (Tiles.edge j - 1)
noncomputable def zey (j:ℕ):eRaw j ≤ B:=min_le_left _ _
noncomputable def zaF (j:ℕ):eRaw j < 2^32:=(zey j).trans_lt (by decide +kernel)
noncomputable def zde:Tiles.edge origin = 37:=by rw [← RegTable.edgeFast_eq]; decide +kernel
noncomputable def zgP:Tiles.edge F0 ≤ B:=by rw [← RegTable.edgeFast_eq]; decide +kernel
noncomputable def edge_top1_succ_gt:B < Tiles.edge (F0+1):=by rw [← RegTable.edgeFast_eq]; decide +kernel
noncomputable def IV {j1 j2:ℕ} (h12:j1 ≤ j2) (h2:j2 ≤ 1378559) :
    Tiles.edge j1 ≤ Tiles.edge j2:=by
  have hpos2:0 < Tiles.edge j2:=by
    by_contra! hz; have h0:Tiles.edge j2 = 0:=by omega
    have h1:=(TilesChecked.cutoff h2 (by decide:0 < 1)).mp (by omega:Tiles.edge j2 ≤ 1)
    have hlb:YP 1 = 0:=by
      have h:=IT (n:=1) (by decide); simp only [Nat.cast_one,Real.log_one,mul_zero] at h
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith only [h.1]:(YP 1:ℝ) ≤ 0))
    have:j2 = 0:=by omega
    subst this; exact absurd h0 (by rw [← RegTable.edgeFast_eq]; decide +kernel)
  exact (TilesChecked.cutoff (by omega) hpos2).mpr (h12.trans ((TilesChecked.cutoff h2 hpos2).mp le_rfl))
noncomputable def zez {j1 j2:ℕ} (h12:j1 ≤ j2) (h2:j2 ≤ 1378559):eRaw j1 ≤ eRaw j2 :=
  min_le_min_left B (Nat.sub_le_sub_right (IV h12 h2) 1)
noncomputable def eRaw_gap {j s:ℕ} (hj:origin ≤ j) (hjs:j+s ≤ origin+zw) :
    eRaw (j+s) - eRaw j ≤ 2605*s:=by
  set l:=eRaw j
  set u:=eRaw (j+s)
  by_cases hle:u ≤ l
  · omega
  · have hlt:l < u:=by omega
    have huB:u ≤ B:=zey (j+s)
    have hl_lt_B:l < B:=hlt.trans_le huB
    have hej_pos:37 ≤ Tiles.edge j:=zde ▸ IV hj (by dsimp only [origin,zw] at *; omega)
    have hejs_pos:37 ≤ Tiles.edge (j+s):=hej_pos.trans (IV (by omega) (by dsimp only [origin,zw] at *; omega))
    have hl_eq:l = Tiles.edge j - 1:=by
      dsimp only [l,eRaw] at hl_lt_B ⊢
      exact min_eq_right (by omega)
    have hu_le_e:u ≤ Tiles.edge (j+s) - 1:=min_le_right _ _
    have hjl:j ≤ YP (l+1) :=
      (TilesChecked.cutoff (by dsimp only [origin,zw] at *; omega) (by omega)).mp (by omega)
    have hju:YP u < j+s:=by
      by_contra! hge
      have:=(TilesChecked.cutoff (by dsimp only [origin,zw] at *; omega) (by omega)).mpr hge
      omega
    have hbl:=IT (n:=l+1) (by omega)
    have hbu:=IT (n:=u) (by omega)
    have hlog_l:(j:ℝ) ≤ 49152*Real.log ((l+1:ℕ):ℝ):=by
      have:(j:ℝ) ≤ (YP (l+1):ℝ):=by exact_mod_cast hjl
      linarith only [this,hbl.1]
    have hlog_u:49152*Real.log (u:ℝ) < (j:ℝ)+(s:ℝ):=by
      have:(YP u:ℝ)+1 ≤ (j:ℝ)+(s:ℝ):=by exact_mod_cast (show YP u+1 ≤ j+s by omega)
      linarith only [this,hbu.2]
    have hl1_pos:(0:ℝ) < ((l+1:ℕ):ℝ):=by positivity
    have hu_pos:(0:ℝ) < (u:ℝ):=by exact_mod_cast (show 0 < u by omega)
    have hdiv_pos:(0:ℝ) < (u:ℝ)/((l+1:ℕ):ℝ):=div_pos hu_pos hl1_pos
    have hlog_diff:Real.log ((u:ℝ)/((l+1:ℕ):ℝ)) < (s:ℝ)/49152:=by
      rw [Real.log_div hu_pos.ne' hl1_pos.ne']
      linarith only [hlog_l,hlog_u]
    have hone_sub:1 - ((l+1:ℕ):ℝ)/(u:ℝ) ≤ Real.log ((u:ℝ)/((l+1:ℕ):ℝ)):=by
      have h:=Real.one_sub_inv_le_log_of_pos hdiv_pos
      rwa [inv_div] at h
    have hmul:(u:ℝ) - ((l+1:ℕ):ℝ) < (u:ℝ)*((s:ℝ)/49152):=by
      have h1:(1 - ((l+1:ℕ):ℝ)/(u:ℝ))*(u:ℝ) < ((s:ℝ)/49152)*(u:ℝ) :=
        mul_lt_mul_of_pos_right (hone_sub.trans_lt hlog_diff) hu_pos
      have h2:(1 - ((l+1:ℕ):ℝ)/(u:ℝ))*(u:ℝ) = (u:ℝ) - ((l+1:ℕ):ℝ):=by
        field_simp [hu_pos.ne']
      linarith only [h1,h2]
    have huR:(u:ℝ) ≤ 128000000:=by exact_mod_cast huB
    have hs_pos:0 < s:=by
      by_contra! hs0
      have:s = 0:=by omega
      subst this
      dsimp only [l,u] at hlt
      rw [Nat.add_zero] at hlt
      exact lt_irrefl _ hlt
    have ziS:(u:ℝ) - ((l+1:ℕ):ℝ) < 2605*(s:ℝ):=by
      have h1:(u:ℝ)*((s:ℝ)/49152) ≤ 128000000*((s:ℝ)/49152) :=
        mul_le_mul_of_nonneg_right huR (by positivity)
      have hs1:(0:ℝ) ≤ (s:ℝ):=Nat.cast_nonneg s
      linarith only [hmul,h1,hs1]
    have hnat:((u - l:ℕ):ℝ) < ((2605*s+1:ℕ):ℝ):=by
      rw [Nat.cast_sub hlt.le]; push_cast at ziS ⊢; linarith only [ziS]
    exact Nat.lt_succ_iff.mp ((Nat.cast_lt (α:=ℝ)).mp hnat)
noncomputable def cellCount_eq_count {q s a i:ℕ} (hs:0 < s) (ha:a < q)
    (hi:i < zw/s) (YW:s ∣ zw) :
    Ua q (eRaw (origin+s*i)+1) (eRaw (origin+s*(i+1)) - eRaw (origin+s*i)) a =
      count q B (zc s) 1 a i:=by
  have hsi_le:origin+s*(i+1) ≤ origin+zw:=by
    have hmul:s*(zw/s) = zw:=Nat.mul_div_cancel' YW
    have:s*(i+1) ≤ s*(zw/s):=Nat.mul_le_mul_left s hi
    omega
  have hsi_mono:s*i ≤ s*(i+1):=Nat.mul_le_mul_left s (Nat.le_succ i)
  have hsi1_bound:origin+s*(i+1) ≤ 1378559:=hsi_le.trans (by decide)
  have hsi0_bound:origin+s*i ≤ 1378559:=(Nat.add_le_add_left hsi_mono origin).trans hsi1_bound
  set l:=eRaw (origin+s*i)
  set u:=eRaw (origin+s*(i+1))
  have hlu:l ≤ u:=zez (Nat.add_le_add_left hsi_mono origin) hsi1_bound
  have huB:u ≤ B:=zey _
  have hl36:36 ≤ l:=by
    have h0:36 ≤ eRaw origin:=by unfold eRaw; rw [zde]; decide
    exact h0.trans (zez (Nat.le_add_right _ _) hsi0_bound)
  have hmem_iff:∀ n,(1 < n ∧ n ≤ B ∧ n.Coprime zh ∧ zc s n = i ∧ n % q = a) ↔
      (l+1 ≤ n ∧ n ≤ u ∧ n.Coprime zh ∧ n % q = a):=by
    intro n
    have hn_low_iff:∀ (hn:0 < n),n ≤ B → (l < n ↔ origin+s*i ≤ YP n):=fun hn hnB =>by
      dsimp only [l,eRaw]
      have he_pos:37 ≤ Tiles.edge (origin+s*i) :=
        zde ▸ IV (Nat.le_add_right _ _) hsi0_bound
      have hcut:=TilesChecked.cutoff (j:=origin+s*i) (n:=n) hsi0_bound hn
      constructor
      · intro hlt
        have:Tiles.edge (origin+s*i) ≤ n:=by
          have h1:min B (Tiles.edge (origin+s*i) - 1) < n:=hlt
          have h2:Tiles.edge (origin+s*i) - 1 < n:=by
            by_contra! hge
            exact absurd (le_min hnB hge) (not_le.mpr h1)
          omega
        exact hcut.mp this
      · intro hge
        have h1:Tiles.edge (origin+s*i) ≤ n:=hcut.mpr hge
        exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hn_hi_iff:∀ (hn:0 < n),n ≤ B → (n ≤ u ↔ YP n < origin+s*(i+1)):=fun hn hnB =>by
      dsimp only [u,eRaw]
      have he_pos:37 ≤ Tiles.edge (origin+s*(i+1)) :=
        zde ▸ IV (Nat.le_add_right _ _) hsi1_bound
      have hcut:=TilesChecked.cutoff (j:=origin+s*(i+1)) (n:=n) hsi1_bound hn
      constructor
      · intro hle
        by_contra! hge
        have h1:Tiles.edge (origin+s*(i+1)) ≤ n:=hcut.mpr hge
        have h2:n ≤ Tiles.edge (origin+s*(i+1)) - 1:=hle.trans (min_le_right _ _)
        omega
      · intro hlt
        have h1:n < Tiles.edge (origin+s*(i+1)):=by
          by_contra! hge; exact absurd (hcut.mp hge) (not_le.mpr hlt)
        exact le_min hnB (by omega)
    constructor
    · rintro ⟨h1,hB,hc,hcb,Ye⟩
      have hn:0 < n:=by omega
      have h37:origin ≤ YP n:=by
        have htb:∀ k:Fin 37,k.val.Coprime zh → k.val = 1:=by decide +kernel
        have hge37:37 ≤ n:=by
          by_contra! z
          have hne:n ≠ 1:=by omega
          exact hne (htb ⟨n,z⟩ hc)
        unfold origin; rw [← zgm]; exact zi7 (by decide) hge37
      have hlo:origin+s*i ≤ YP n:=by
        unfold zc at hcb
        have hdm:=Nat.div_add_mod (YP n - origin) s
        rw [hcb] at hdm; omega
      have hhi:YP n < origin+s*(i+1):=by
        unfold zc at hcb
        have hdm:=Nat.div_add_mod (YP n - origin) s
        rw [hcb] at hdm
        have hml:=Nat.mod_lt (YP n - origin) hs
        rw [Nat.mul_add,Nat.mul_one]; omega
      exact ⟨(hn_low_iff hn hB).mpr hlo,(hn_hi_iff hn hB).mpr hhi,hc,Ye⟩
    · rintro ⟨h1,h2,hc,Ye⟩
      have hn:0 < n:=by omega
      have hB:n ≤ B:=h2.trans huB
      have hlo:=(hn_low_iff hn hB).mp (by omega)
      have hhi:=(hn_hi_iff hn hB).mp h2
      refine ⟨by omega,hB,hc,?_,Ye⟩
      unfold zc
      have hge:s*i ≤ YP n - origin:=by omega
      have hlt:YP n - origin < s*(i+1):=by rw [Nat.mul_add,Nat.mul_one] at hhi; omega
      have h1':i ≤ (YP n - origin)/s:=(Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact hge)
      have h2':(YP n - origin)/s < i+1:=(Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact hlt)
      omega
  rw [Pg]
  have hcard1:(∑ t:zf B 1,if index (zc s) t = i ∧ YQ t % q = a % q then 1 else 0) =
      (Finset.univ.filter (fun x:KM B =>zc s (value x) = i ∧ (value x) % q = a)).card:=by
    rw [Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (KM B)) _ _ (fun t =>by
      simp [index,YQ,Equiv.funUnique,Nat.mod_eq_of_lt ha])
  rw [hcard1]
  unfold Ua
  apply Finset.card_bij (fun k hk =>
      ⟨⟨l+1+k,Nat.lt_succ_of_le ((by have:=mem_range.mp (mem_filter.mp hk).1; omega:l+1+k ≤ u).trans huB)⟩,
        ⟨show 1 < l+1+k from Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hl36 (Nat.le_trans (Nat.le_succ l) (Nat.le_add_right _ _))),(mem_filter.mp hk).2.1⟩⟩)
  · intro k hk
    have hlt:=mem_range.mp (mem_filter.mp hk).1
    obtain ⟨hc,Ye⟩:=(mem_filter.mp hk).2
    have hm:=(hmem_iff (l+1+k)).mpr ⟨by omega,by omega,hc,Ye⟩
    exact mem_filter.mpr ⟨mem_univ _,hm.2.2.2.1,hm.2.2.2.2⟩
  · intro k1 _ k2 _ heq
    have hv:l+1+k1 = l+1+k2:=congrArg (fun x:KM B =>x.val.val) heq
    omega
  · intro x hx
    obtain ⟨hcb,Ye⟩:=(mem_filter.mp hx).2
    have hxB:value x ≤ B:=Nat.lt_succ_iff.mp x.val.isLt
    have hm:=(hmem_iff (value x)).mp ⟨x.prop.1,hxB,x.prop.2,hcb,Ye⟩
    have hv1:l+1 ≤ value x:=hm.1
    have hv2:value x ≤ u:=hm.2.1
    refine ⟨value x - (l+1),mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,?_⟩
    · rw [show l+1+(value x - (l+1)) = value x by omega]; exact x.prop.2
    · rw [show l+1+(value x - (l+1)) = value x by omega]; exact Ye
    · apply Subtype.ext; apply Fin.ext; dsimp only [value] at hv1 ⊢; omega
end FoldCore
end
section
namespace EdgeTable
open Finset Words Tiles TilesChecked IntegerBin CoarseShort Center ShiftPack NodeBase FoldCore
noncomputable def me0:{v:ℕ // v = Yj 7 576 32}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me1:{v:ℕ // v = Yj 6 1152 64}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me2:{v:ℕ // v = Yj 5 2304 128}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me3:{v:ℕ // v = Yj 4 4608 256}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me4:{v:ℕ // v = Yj 3 9216 512}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me5:{v:ℕ // v = Yj 2 18432 1024}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me6:{v:ℕ // v = Yj 1 36864 2048}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def me7:{v:ℕ // v = Yj 0 73728 4096}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zcp:{v:ℕ // v = zm 32 256}:=by refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def za4 (x:ℕ):ℕ :=
  zb (Va me0.val 288 32 x) fun x =>
  zb (Va me1.val 576 64 x) fun x =>
  zb (Va me2.val 1152 128 x) fun x =>
  zb (Va me3.val 2304 256 x) fun x =>
  zb (Va me4.val 4608 512 x) fun x =>
  zb (Va me5.val 9216 1024 x) fun x =>
  zb (Va me6.val 18432 2048 x) fun x =>
  Va me7.val 36864 4096 x
noncomputable def ztY (x:ℕ):za4 x = VS 8 288 32 x:=by
  unfold za4
  simp only [bindN_eq,Va,me0.property,me1.property,me2.property,me3.property,
    me4.property,me5.property,me6.property,me7.property]
  simp only [VS,bindN_eq]
noncomputable def zcG (b:ℕ):ℕ :=
  if Nat.beq b 3584 then
    zb (Nat.sub (za4 (Uu 3584)) zcp.val) fun raw =>
    Nat.add (Nat.land raw (Nat.sub (Nat.shiftLeft 1 1376) 1)) (Nat.shiftLeft B 1376)
  else if Nat.ble 3585 b then 0
  else Nat.sub (za4 (Uu b)) zcp.val
noncomputable def zwp {b:ℕ} (hb0:693 ≤ b) :
    zcG b = word (2^32) 256 (fun i =>if 256*b+i ≤ 917547 then eRaw (256*b+i) else 0):=by
  by_cases hgt:3585 ≤ b
  · have hne:Nat.beq b 3584 = false:=Bool.eq_false_iff.mpr (fun h =>by have:=Nat.eq_of_beq_eq_true h; omega)
    have hle:Nat.ble 3585 b = true:=Nat.ble_eq.mpr hgt
    unfold zcG; rw [hne,if_neg Bool.false_ne_true,hle,if_pos rfl]
    symm; apply sum_eq_zero; intro i _; dsimp only; rw [if_neg (by omega),Nat.zero_mul]
  · have hble:b ≤ 3584:=by omega
    have hlt5385:b < 5385:=by omega
    have hedge_lt32:∀ i < 256,Tiles.edge (256*b+i) < 2^32:=fun i hi =>by
      have hle_max:Tiles.edge (256*b+i) ≤ Tiles.edge 917760:=IV (by omega) (by decide +kernel)
      exact hle_max.trans_lt (by rw [← RegTable.edgeFast_eq]; decide +kernel)
    have hedge_ge1:∀ i < 256,1 ≤ Tiles.edge (256*b+i):=fun i hi =>by
      have hge:Tiles.edge 177408 ≤ Tiles.edge (256*b+i):=IV (by omega) (by omega)
      exact (by rw [← RegTable.edgeFast_eq]; decide +kernel:1 ≤ Tiles.edge 177408).trans hge
    have hraw:Nat.sub (za4 (Uu b)) zcp.val =
        word (2^32) 256 (fun i =>Tiles.edge (256*b+i) - 1):=by
      have hsh:za4 (Uu b) = word (2^32) 256 (fun i =>Tiles.edge (256*b+i)):=by
        rw [ztY,zlg hlt5385]
        have h256:(256:ℕ) = 2^8:=by decide
        have h1:=Pd 8 288 32 (by decide) (by decide) (fun i =>Tiles.edge (256*b+i)) hedge_lt32
        simpa only [← h256] using h1
      have h1s:zcp.val = word (2^32) 256 (fun _ =>1) :=
        zcp.property.trans (QG 32 256 (by decide))
      rw [ZN,hsh,h1s,J4 _ _ _ _ (fun i hi =>hedge_ge1 i hi)]
    by_cases heq3584:b = 3584
    · subst heq3584
      unfold zcG
      rw [show Nat.beq 3584 3584 = true from rfl,if_pos rfl,bindN_eq,hraw]
      have hfit32:∀ i < 256,Tiles.edge (256*3584+i) - 1 < 2^32 :=
        fun i hi =>lt_of_le_of_lt (Nat.sub_le _ _) (hedge_lt32 i hi)
      have VP:=IE (w:=32) (n:=256) (k:=43) (by decide) (by decide)
        (fun i =>Tiles.edge (256*3584+i) - 1) hfit32
      unfold VB at VP
      rw [show Nat.mul 32 43 = 1376 by decide] at VP
      rw [Zg,VP,ZP,show B <<< 1376 = word (2^32) 256 (fun i =>if i = 43 then B else 0) by
        unfold word; rw [Finset.sum_eq_single 43]
        · dsimp only; rw [if_pos rfl,show (1376:ℕ) = 32*43 by decide,Nat.shiftLeft_eq,pow_mul]
        · intro i _ hne; dsimp only; rw [if_neg hne,Nat.zero_mul]
        · intro h; exact absurd (mem_range.mpr (by decide)) h,Z2]
      apply sum_congr rfl; intro i hi
      dsimp only; refine congrArg (· * (2^32)^i) ?_
      by_cases h43:i < 43
      · rw [if_pos h43,if_neg (by omega),Nat.add_zero,if_pos (by omega)]
        have hleB:Tiles.edge (256*3584+i) ≤ B :=
          (IV (by dsimp only [F0]; omega) (by decide +kernel)).trans zgP
        unfold eRaw; exact (min_eq_right (by omega)).symm
      · by_cases he43:i = 43
        · subst he43; rw [if_neg (by decide),if_pos rfl,Nat.zero_add,if_pos (by decide)]
          unfold eRaw; have hgtB:=edge_top1_succ_gt
          rw [show 256*3584+43 = F0+1 by decide]
          exact (min_eq_left (by omega)).symm
        · rw [if_neg h43,if_neg he43,Nat.add_zero,if_neg (by omega)]
    · have hne:Nat.beq b 3584 = false:=Bool.eq_false_iff.mpr (fun h =>heq3584 (Nat.eq_of_beq_eq_true h))
      have hbf:Nat.ble 3585 b = false:=Bool.eq_false_iff.mpr (fun h =>hgt (Nat.le_of_ble_eq_true h))
      unfold zcG; rw [hne,if_neg Bool.false_ne_true,hbf,if_neg Bool.false_ne_true,hraw]
      apply sum_congr rfl; intro i hi
      have hlt256:=mem_range.mp hi
      dsimp only; refine congrArg (· * (2^32)^i) ?_
      rw [if_pos (by omega)]
      have hleB:Tiles.edge (256*b+i) ≤ B :=
        (IV (by dsimp only [F0]; omega) (by decide +kernel)).trans zgP
      unfold eRaw; exact (min_eq_right (by omega)).symm
noncomputable def E2:ℕ → ℕ → ℕ
  | 0,b =>zcG b
  | d+1,b =>
    zb (Nat.shiftLeft 1 d) fun n =>
    Nat.add (E2 d b) (Nat.shiftLeft (E2 d (Nat.add b n)) (Nat.mul 8192 n))
noncomputable def zmp:∀ d b,693 ≤ b →
    E2 d b =
      word (2^32) (256*2^d) (fun k =>if 256*b+k ≤ 917547 then eRaw (256*b+k) else 0):=by
  intro d
  induction d with
  | zero =>intro b hb; simpa only [E2,pow_zero,Nat.mul_one] using zwp hb
  | succ d ih =>
    intro b hb
    rw [E2,bindN_eq]
    simp only [Zg,Zh,ZP,Nat.one_shiftLeft]
    have h2d:=Nat.two_pow_pos d
    rw [ih b hb,ih (b+2^d) (by omega),
      show 256*2^(d+1) = 256*2^d+256*2^d by rw [pow_succ']; ring,
      Words.split (2^32) (256*2^d) (256*2^d),
      Nat.shiftLeft_eq,show 8192*2^d = 32*(256*2^d) by ring,pow_mul,
      Nat.mul_comm _ ((2^32)^(256*2^d))]
    refine congrArg (fun z =>word (2^32) (256*2^d) _+((2^32)^(256*2^d))*z) ?_
    apply sum_congr rfl; intro k _
    dsimp only; rw [show 256*(b+2^d)+k = 256*b+(256*2^d+k) by ring]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zcP:{v:ℕ // v = Nat.shiftRight (E2 12 693) 2400}:=by
  refine ⟨?v,?h⟩; case h =>reduce; rfl
noncomputable def zl0:zcP.val = word (2^32) 740065 (fun r =>eRaw (origin+r)):=by
  rw [zcP.property,zmp 12 693 le_rfl,Qv]
  set f:=fun k =>if 256*693+k ≤ 917547 then eRaw (256*693+k) else 0
  have YX:∀ k < 256*2^12,f k < 2^32:=fun k _ =>by
    dsimp [f]; split_ifs; exact zaF _; exact Nat.two_pow_pos 32
  have hlo:=QD (2^32) 75 f (Nat.two_pow_pos 32) (fun k hk =>YX k (by omega))
  have hsp1:word (2^32) (256*2^12) f >>> 2400 =
      word (2^32) 1048501 (fun r =>f (75+r)):=by
    rw [show 256*2^12 = 75+1048501 by decide,Words.split (2^32) 75 1048501,
      Nat.shiftRight_eq_div_pow,show (2400:ℕ) = 32*75 by decide,
      pow_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos 32)),
      Nat.div_eq_of_lt hlo,Nat.zero_add]
  rw [hsp1,Z9 (by decide:740065 ≤ 1048501)]
  apply sum_congr rfl; intro r hr
  have hlt:=mem_range.mp hr
  dsimp only [f]; refine congrArg (· * (2^32)^r) ?_
  have zE:256*693+(75+r) = origin+r:=by dsimp only [origin]; omega
  rw [zE]
  by_cases hle:r < 740065
  · rw [if_pos (by dsimp only [origin]; omega),if_pos hle]
  · rw [if_neg (by dsimp only [origin]; omega),if_neg hle]
end EdgeTable
end

end B6f45

end
