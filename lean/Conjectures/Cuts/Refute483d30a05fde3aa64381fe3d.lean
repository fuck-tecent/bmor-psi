import Mathlib
-- Bit sieve by nuittk, goldbach-proofs commit 761436fa7 (namespace Band).

namespace Band

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

private def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

private theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

private def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n+1 =>
    let c := composites b n
    if c.testBit (n+2) then c else c ||| strike b (n+2)

private theorem composites_spec (b i n : ℕ) (hi : i < b) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n+1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i with
  | zero =>
    have hthree : (3:ℕ) = 2^2-1 := by decide
    rw [composites,hthree,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p,hp,_,_,h⟩;omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih i hi]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,hw⟩
        exact ⟨p,by omega,hw⟩
      · rintro ⟨p,hp,hle,hd,hp2⟩
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact ⟨p,by omega,hle,hd,hp2⟩
        have hlt := lt_of_le_of_lt (hle.trans (Nat.sqrt_le_self _)) hi
        obtain hbad|⟨q,hq,hqle,hqd,hq2⟩ := (ih _ hlt).mp h
        · omega
        · exact ⟨q,hq,(hqle.trans (Nat.sqrt_le_self _)).trans hle,dvd_trans hqd hd,hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true,ih i hi, strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h|⟨p,hp,h⟩)|⟨hs,hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p,by omega,h⟩
        · exact Or.inr ⟨n+2,le_rfl,hs,hd,by omega⟩
      · rintro (h|⟨p,hp,hs,hd,hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact Or.inl (Or.inr ⟨p,by omega,hs,hd,hp2⟩)
        · exact Or.inr ⟨hs,hd⟩

def primeMask (b : ℕ) : ℕ :=
  ((1 <<< b) - 1) ^^^ (composites b b.sqrt % (1 <<< b))

theorem is_prime (b i : ℕ) (hi : i < b) :
    (primeMask b).testBit i = true ↔ Nat.Prime i := by
  simp only [primeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and, Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,composites_spec b i b.sqrt hi,Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt),?_⟩
    intro m hm hmi hd
    exact h (Or.inr ⟨m,by have := Nat.sqrt_le_sqrt hi.le;omega,hmi,hd,hm⟩)
  · rintro ⟨hi',h⟩ (hl|⟨p,_,hle,hd,hp⟩)
    · omega
    · exact h p hp hle hd



end Band


namespace SH
def M : ℕ := Band.primeMask (1 <<< 20)
def mask : ℕ := ((1 <<< (1 <<< 20)) - 1) / ((1 <<< 32) - 1)
def digit (x r : ℕ) := ((x >>> r) &&& mask) % ((1 <<< 32) - 1)
def tally (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => tally x r + digit x r
def count (a : ℕ) := tally (M % (1 <<< (a+1))) 32

def idx (a : ℕ) := ((Finset.Icc 2 a).filter Nat.Prime).card

theorem ones (l : List ℕ) (h : ∀ i ∈ l, 32 ∣ i) :
    (l.map (fun i => 2^i)).sum ≡ l.length [MOD 4294967295] := by
  induction l with
  | nil => exact Nat.ModEq.refl _
  | cons a l ih =>
    have hc : 2^a ≡ 1 [MOD 4294967295] := by
      obtain ⟨j,hj⟩ := h a (by simp)
      rw [hj,pow_mul]
      simpa only [one_pow] using Nat.ModEq.pow j (by decide : 2^32 ≡ 1 [MOD 4294967295])
    rw [List.map_cons, List.sum_cons, List.length_cons, add_comm l.length]
    exact hc.add (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem dx {x r : ℕ} (bd : ∀ i, x.testBit i = true → i < 1048576) (hr : r < 32) :
    digit x r = (x.bitIndices.toFinset.filter (fun i => i % 32 = r)).card := by
  let z := (x >>> r) &&& mask
  have aux (i : ℕ) : i ∈ z.bitIndices ↔ x.testBit (r+i) = true ∧ 32 ∣ i := by
    simp only [z,Nat.mem_bitIndices,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
    refine and_congr_right fun hi => ?_
    have ht := bd _ hi
    unfold mask
    simp only [Nat.shiftLeft_eq,one_mul]
    rw [show (2:ℕ)^20 = 32*32768 by decide]
    apply Band.maskBits
    · decide
    · omega
  have he : z.bitIndices.toFinset.card =
      (x.bitIndices.toFinset.filter (fun i => i % 32 = r)).card := by
    refine Finset.card_bij (fun i _ => r+i) ?_ (by intros; omega) ?_
    · intro i hi
      obtain ⟨h,g⟩ := (aux i).mp (List.mem_toFinset.mp hi)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr h),by omega⟩
    · intro i hi
      obtain ⟨h,g⟩ := Finset.mem_filter.mp hi
      have hm := Nat.mem_bitIndices.mp (List.mem_toFinset.mp h)
      have hr' : r+(i-r) = i := by omega
      exact ⟨i-r,List.mem_toFinset.mpr ((aux _).mpr ⟨by rw [hr'];exact hm,by omega⟩),hr'⟩
  have hm := ones z.bitIndices (fun i hi => ((aux _).mp hi).2)
  rw [Nat.sum_map_two_pow_bitIndices] at hm
  have hlen : z.bitIndices.length < 4294967295 := by
    rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    have ht : z.bitIndices.toFinset ⊆ Finset.range 1048576 := by
      intro i hi
      have hi' := bd _ ((aux i).mp (List.mem_toFinset.mp hi)).1
      exact Finset.mem_range.mpr (by omega)
    have hc := Finset.card_le_card ht
    rw [Finset.card_range] at hc
    omega
  rw [← he,List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  exact Eq.trans hm (Nat.mod_eq_of_lt hlen)

theorem total (x r : ℕ) : tally x r = ∑ i ∈ Finset.range r, digit x i := by
  induction r with
  | zero => simp [tally]
  | succ r ih => rw [tally, ih, Finset.sum_range_succ]

theorem ci (a : ℕ) (ha : a < 1048576) : count a = idx a := by
  let x := M % (1 <<< (a+1))
  have hx : ∀ i, x.testBit i = true → i < 1048576 := by
    intro i h
    simp only [x,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at h
    omega
  have he : x.bitIndices.toFinset = (Finset.Icc 2 a).filter Nat.Prime := by
    ext i
    change i ∈ (M % (1 <<< (a+1))).bitIndices.toFinset ↔ _
    simp only [List.mem_toFinset,Nat.mem_bitIndices,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Finset.mem_filter,Finset.mem_Icc]
    by_cases h : i ≤ a
    · have hi : i < 1 <<< 20 := lt_of_le_of_lt h ha
      rw [show M.testBit i = true ↔ Nat.Prime i from Band.is_prime _ _ hi]
      exact ⟨fun h' => ⟨⟨h'.2.two_le,h⟩,h'.2⟩,fun h' => ⟨by omega,h'.2⟩⟩
    · simp [h,show ¬ i < a + 1 by omega]
  change tally x 32 = _
  rw [total]
  calc
    _ = ∑ i ∈ Finset.range 32, (x.bitIndices.toFinset.filter (fun a => a % 32=i)).card :=
      Finset.sum_congr rfl (fun i hi => dx hx (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter _ _ (fun a : ℕ => a % 32),
        Finset.filter_true_of_mem (by intros; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))),he]
      rfl

def prod (a : ℕ) : ℕ → ℕ
| 0 => 1
| i+1 => (a+i+1) * prod a i
def wide : ℕ → ℕ
| 0 => 1
| i+1 => wide i * prod (i*128) 128
def fac (n : ℕ) := wide (n/128) * prod (n/128*128) (n % 128)
def ch (n j : ℕ) := fac n / (fac j * fac (n-j))
def W (x y : ℕ) := ch (x+y) x * ch (23270-x-y) (11635-x)
def rank (p : ℕ) := count (p-1) - count 856117
def wt (p : ℕ) :=
  if decide (p ≤ 1016118) && M.testBit p && M.testBit (1872236-p) then W (rank p) (rank (1872236-p)) else 0
def blk : ℕ → ℕ → ℕ
| 0,p => wt p
| i+1,p => blk i p + blk i (p+2^i)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd0 : 40000*blk 14 856118 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd1 : 40000*blk 14 872502 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd2 : 40000*blk 14 888886 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd3 : 40000*blk 14 905270 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd4 : 40000*blk 14 921654 < 75 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd5 : 40000*blk 14 938038 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd6 : 40000*blk 14 954422 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd7 : 40000*blk 14 970806 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd8 : 40000*blk 14 987190 < 2 * ch 23270 11635 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
theorem bd9 : 40000*blk 14 1003574 < 2 * ch 23270 11635 := by decide +kernel
theorem cnum : count 1016118 - count 856117 = 11636 := by decide +kernel

open Finset
def P := (Finset.Icc 856118 1016118).filter Nat.Prime
def H := (P.product P).filter (fun e => e.1+e.2=1872236)
def R (p : ℕ) := (P.filter (fun x => x < p)).card
theorem product (a k : ℕ) : a.factorial * prod a k = (a+k).factorial := by
  induction k with
  | zero => simp [prod]
  | succ k ih => rw [prod,← Nat.add_assoc,Nat.factorial_succ,← ih,mul_left_comm]
theorem wfac (i : ℕ) : wide i = (i*128).factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [wide,ih,product,Nat.succ_mul]
theorem fact (n : ℕ) : fac n = n.factorial := by
  rw [fac,wfac,product,add_comm,Nat.mod_add_div']
theorem ck (x y : ℕ) (h : y ≤ x) : ch x y = Nat.choose x y := by
  rw [ch,fact,fact,fact,Nat.choose_eq_factorial_div_factorial h]

theorem union (a : ℕ) (ha : 856117 ≤ a) (hu : a<1048576) :
    count a - count 856117 = ((Icc 856118 a).filter Nat.Prime).card := by
  rw [ci a hu,ci 856117 (by decide),idx,idx, ← card_sdiff_of_subset
    (show (Icc 2 856117).filter Nat.Prime ⊆ (Icc 2 a).filter Nat.Prime by
      intro x hx
      simp only [mem_filter,mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1,hx.1.2.trans ha⟩,hx.2⟩)]
  apply congrArg Finset.card
  ext x
  simp only [mem_sdiff,mem_filter,mem_Icc]
  by_cases h : Nat.Prime x <;> simp [h]; omega

theorem cp : P.card = 11636 := (union 1016118 (by decide) (by decide)).symm.trans cnum

theorem mem {p : ℕ} (h : p ∈ P) : (856118 ≤ p ∧ p ≤ 1016118) ∧ Nat.Prime p := by
  simpa only [P,mem_filter,mem_Icc] using h
theorem rk (p : ℕ) (hp : p ∈ P) : rank p = R p := by
  have hh := (mem hp).1
  rw [rank, union _ (by omega) (by omega),R]
  apply congrArg Finset.card
  ext x
  simp only [P,mem_filter,mem_Icc]
  by_cases h : Nat.Prime x <;> simp [h]; omega
theorem rb (p : ℕ) (hp : p ∈ P) : R p ≤ 11635 := by
  have h : P.filter (fun x => x < p) ⊂ P :=
    ⟨filter_subset _ _,fun hu => (lt_irrefl p) (mem_filter.mp (hu hp)).2⟩
  have hn := card_lt_card h
  rw [cp] at hn
  unfold R;omega
theorem hp {p : ℕ} (h : p ∈ P) : M.testBit p = true :=
  (Band.is_prime (1 <<< 20) p (show p < 1048576 by have := (mem h).1;omega)).mpr (mem h).2

theorem I (i p : ℕ) : blk i p = ∑ x ∈ Ico p (p+2^i), wt x := by
  induction i generalizing p with
  | zero =>
    rw [pow_zero,show Ico p (p+1) = {p} by simp,sum_singleton,blk]
  | succ i ih =>
    rw [blk,ih,ih,sum_Ico_consecutive wt (Nat.le_add_right _ _) (Nat.le_add_right _ _),pow_succ,Nat.mul_two,Nat.add_assoc]

def cost (e : ℕ × ℕ) :=
  Nat.choose (R e.1+R e.2) (R e.1) * Nat.choose (23270-R e.1-R e.2) (11635-R e.1)
theorem wt_eq (e : ℕ × ℕ) (ha : e.1 ∈ P) (hb : e.2 ∈ P) (hs : e.1+e.2=1872236) :
    wt e.1 = cost e := by
  have hy : 1872236 - e.1 = e.2 := by omega
  have h1 := rb _ ha
  have h2 := rb _ hb
  rw [wt,hy,hp ha,hp hb,decide_eq_true (mem ha).1.2]
  simp only [Bool.and_true, ite_true, W, rk _ ha, rk _ hb, cost, ck _ _ (show R e.1 ≤ R e.1+R e.2 by omega),
    ck _ _ (show 11635-R e.1 ≤ 23270-R e.1-R e.2 by omega)]

def pairs (s : Finset ℕ) := (s.product s).filter (fun e => e.1+e.2=1872236)
theorem below (s : Finset ℕ) (hs : s = P) :
    ∑ e ∈ pairs s, cost e ≤ ∑ p ∈ Ico 856118 1019958, wt p := by
  have hm (e : ℕ × ℕ) (he : e ∈ pairs s) : (e.1 ∈ P ∧ e.2 ∈ P) ∧ e.1+e.2=1872236 := by
    unfold pairs at he
    rw [mem_filter] at he
    exact ⟨hs ▸ (Finset.mem_product.mp he.1 : e.1 ∈ s ∧ e.2 ∈ s),he.2⟩
  have inj : Set.InjOn Prod.fst (↑(pairs s) : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have hx := (hm a ha).2
    have hy := (hm b hb).2
    exact Prod.ext h (by omega)
  have sub : (pairs s).image Prod.fst ⊆ Ico 856118 1019958 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have hh := (mem (hm _ he).1.1).1
    exact mem_Ico.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f:=wt) (by intros;exact Nat.zero_le _))
  rw [sum_image inj]
  exact le_of_eq (sum_congr rfl (fun e he => (wt_eq e (hm _ he).1.1 (hm _ he).1.2 (hm _ he).2).symm))

theorem seg (j k : ℕ) (hj : 856118 ≤ j) (h : j+16384=k) :
    (∑ p ∈ Ico 856118 j, wt p) + blk 14 j = ∑ p ∈ Ico 856118 k, wt p := by
  rw [I,show j+2^14=k by exact h,sum_Ico_consecutive wt (by omega) (by omega)]

theorem small (s : Finset ℕ) (hs : s = P) : 400 * (∑ e ∈ pairs s, cost e) < Nat.choose 23270 11635 := by
  rw [← ck _ _ (by decide)]
  have h0 := below s hs
  rw [← seg 1003574 1019958 (by decide) rfl] at h0
  rw [← seg 987190 1003574 (by decide) rfl] at h0
  rw [← seg 970806 987190 (by decide) rfl] at h0
  rw [← seg 954422 970806 (by decide) rfl] at h0
  rw [← seg 938038 954422 (by decide) rfl] at h0
  rw [← seg 921654 938038 (by decide) rfl] at h0
  rw [← seg 905270 921654 (by decide) rfl] at h0
  rw [← seg 888886 905270 (by decide) rfl] at h0
  rw [← seg 872502 888886 (by decide) rfl] at h0
  rw [← seg 856118 872502 (by decide) rfl] at h0
  rw [Ico_self,sum_empty] at h0
  have x0 := bd0
  have x1 := bd1
  have x2 := bd2
  have x3 := bd3
  have x4 := bd4
  have x5 := bd5
  have x6 := bd6
  have x7 := bd7
  have x8 := bd8
  have x9 := bd9
  omega
theorem deny (s : Finset ℕ) (hs : s=P) :
    let m := s.card-1
    let r := fun p : ℕ => (s.filter (fun x => x < p)).card
    ¬ Nat.choose (2*m) m ≤ 20^2 * (∑ e ∈ pairs s,
        Nat.choose (r e.1+r e.2) (r e.1) * Nat.choose (2*m-r e.1-r e.2) (m-r e.1)) := by
  have h := small s hs
  have hc : s.card=11636 := hs ▸ cp
  have hr : (fun p : ℕ => (s.filter (fun x => x < p)).card) = R := by rw [hs];rfl
  dsimp only
  have he (p : ℕ) : (s.filter (fun x => x < p)).card = R p := congrFun hr p
  simp only [hc, he, show 11636-1 = (11635:ℕ) by rfl,
    show 2*(11635:ℕ)=23270 by rfl,show (20:ℕ)^2=400 by rfl]
  exact Nat.not_le_of_gt h
end SH


theorem SH.exclude (s : Finset ℕ) (hs : s = SH.P) : ¬ (
        let P := s
        let m := P.card-1
        let R := fun p : ℕ => (P.filter (fun x => x < p)).card
        let H := (P.product P).filter (fun e => e.1+e.2 = 1872236)
        Nat.choose (2*m) m ≤ 20^2*(∑ e ∈ H,
          Nat.choose (R e.1+R e.2) (R e.1) *
          Nat.choose (2*m-R e.1-R e.2) (m-R e.1))) :=
  SH.deny s hs

set_option maxRecDepth 8192 in


theorem Conjectures.Cuts.Refute483d30a05fde3aa64381fe3d : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc (n/2-k^4/2) (n/2+k^4/2)).filter Nat.Prime
        let m := P.card-1
        let R := fun p : ℕ => (P.filter (fun x => x < p)).card
        let H := (P.product P).filter (fun e => e.1+e.2 = n)
        Nat.choose (2*m) m ≤ k^2*(∑ e ∈ H,
          Nat.choose (R e.1+R e.2) (R e.1) *
          Nat.choose (2*m-R e.1-R e.2) (m-R e.1))) := by
  intro H
  have hh := H 20 (by decide) 1872236 (by decide) (by decide) ⟨936118,rfl⟩
  exact SH.exclude ((Finset.Icc (1872236/2-20^4/2) (1872236/2+20^4/2)).filter Nat.Prime)
    (by rw [show 1872236/2-20^4/2 = (856118:ℕ) by rfl, show 1872236/2+20^4/2 = (1016118:ℕ) by rfl]; rfl) hh
