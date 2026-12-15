import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace QCert
def N : ℕ := 1048380
def ones (k : ℕ) := (1 <<< k) - 1
def block (d k : ℕ) := ones (k*d) / ones d
def row (d : ℕ) := block d (N/d+1)
def sieve (f : ℕ → ℕ) : ℕ → ℕ → ℕ
 | 0,d => f d
 | k+1,d => sieve f k d ||| sieve f k (d+2^k)
def front (d : ℕ) := row d <<< (2*d)
def back (d : ℕ) := (row d <<< (N % d)) &&& ones (N+1-2*d)
def P := ones N ^^^ (ones N &&& (ones 3 ||| sieve front 10 2))
def Q := ones N ^^^ (ones N &&& ((1 <<< (N-1)) ||| sieve back 10 2))
def scan : ℕ → ℕ → ℕ
 | 0,x => x
 | k+1,x => let w := scan k x; w ^^^ (w <<< (2^k))
def pref (x : ℕ) := (scan 20 x <<< 1) &&& ones (N+1)
def half (x : ℕ) := x &&& pref x
def count : ℕ → ℕ → ℕ
 | 0,_ => 0
 | k+1,x => ((pref x >>> N) &&& 1) + 2 * count k (half x)
def active (i : ℕ) := P &&& Q &&& pref P &&& (row 16 <<< (2*i+9)) &&& (row 8 <<< (2*i+1))
def signBits (i : ℕ) := pref (half P) ^^^ (row 32 <<< (2*i+25))
def negs (i : ℕ) := active i &&& signBits i
def poss (i : ℕ) := active i ^^^ negs i
theorem ones_eq (k : ℕ) : ones k = 2^k - 1 := by simp [ones, Nat.shiftLeft_eq]

theorem bit_ones (k t : ℕ) : (ones k).testBit t = true ↔ t < k := by
  rw [ones_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem block_mul (d k : ℕ) (hd : 0 < d) :
    block d k * ones d = ones (k*d) := by
  have hp : 0 < ones d := by rw [ones_eq]; have := Nat.one_lt_two_pow (show d ≠ 0 by omega); omega
  induction k with
  | zero => simp [block, ones_eq]
  | succ k ih =>
    have he : ones ((k+1)*d) = (2^d * block d k + 1) * ones d := by
      rw [Nat.add_mul _ 1 (ones d), one_mul, Nat.mul_assoc, ih, Nat.succ_mul, ones_eq, ones_eq, ones_eq,
        pow_add, Nat.mul_comm (2^(k*d)), Nat.mul_sub, Nat.mul_one]
      have h : 0 < 2^(k*d) := Nat.pow_pos (by omega)
      have hh := Nat.mul_le_mul_left (2^d) h; rw [Nat.mul_one] at hh
      have : 0 < 2^d := Nat.pow_pos (by omega)
      omega
    unfold block at *
    rw [he, Nat.mul_div_cancel _ hp]

theorem bit_block (d k t : ℕ) (hd : 0 < d) (ht : t < k*d) :
    (block d k).testBit t = true ↔ d ∣ t := by
  induction k generalizing t with
  | zero => simp at ht
  | succ k ih =>
    have hp := Nat.one_lt_two_pow (show d ≠ 0 by omega)
    have he : block d (k+1) = 2^d * block d k + 1 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < ones d by rw [ones_eq]; omega)
      rw [block_mul _ _ hd, Nat.add_mul _ 1 (ones d), one_mul, Nat.mul_assoc, block_mul _ _ hd,
        Nat.succ_mul, ones_eq, ones_eq, ones_eq, pow_add, Nat.mul_comm (2^(k*d)),
        Nat.mul_sub, Nat.mul_one]
      have h : 1 ≤ 2^(k*d) := Nat.pow_pos (by omega)
      have hh := Nat.mul_le_mul_left (2^d) h; rw [Nat.mul_one] at hh
      omega
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · rename_i h
      rw [show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun e => e ▸ dvd_zero _, fun e => (Nat.eq_zero_of_dvd_of_lt e h).symm⟩
    · rw [Nat.succ_mul] at ht
      rw [ih _ (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]

theorem bit_row (d t : ℕ) (hd : 0 < d) (ht : t ≤ N) :
    (row d).testBit t = true ↔ d ∣ t := by
  apply bit_block _ _ _ hd
  rw [Nat.succ_mul, Nat.mul_comm (N/d)]
  have := Nat.mod_add_div N d
  have := Nat.mod_lt N hd
  omega

theorem bit_sieve (f : ℕ → ℕ) (k d t : ℕ) :
    (sieve f k d).testBit t = true ↔ ∃ e, d ≤ e ∧ e < d + 2^k ∧ (f e).testBit t = true := by
  induction k generalizing d with
  | zero =>
    simp only [sieve, pow_zero]
    exact ⟨fun h => ⟨d,le_rfl,by omega,h⟩, fun ⟨e,h,g,b⟩ => (show e = d by omega) ▸ b⟩
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨e,h,g,b⟩|⟨e,h,g,b⟩) <;> exact ⟨e,by omega,by omega,b⟩
    · rintro ⟨e,h,g,b⟩
      by_cases a : e < d + 2^k
      · exact Or.inl ⟨e,h,a,b⟩
      · exact Or.inr ⟨e,by omega,by omega,b⟩

theorem bit_front (d t : ℕ) (hd : 2 ≤ d) (ht : t ≤ N) :
    (front d).testBit t = true ↔ 2*d ≤ t ∧ d ∣ t := by
  rw [front, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bit_row _ _ (by omega) (by omega)]
  exact and_congr_right fun h => Nat.dvd_sub_iff_left h (dvd_mul_left d 2)

theorem bit_back (d t : ℕ) (hd : 2 ≤ d) (ht : t ≤ N) :
    (back d).testBit t = true ↔ 2*d ≤ N-t ∧ d ∣ N-t := by
  rw [back, Nat.testBit_and, Bool.and_eq_true, bit_ones, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, bit_row _ _ (by omega) (by omega)]
  have hm := Nat.mod_add_div N d
  have hl := Nat.mod_lt N (show 0 < d by omega)
  constructor
  · rintro ⟨⟨h,g⟩,b⟩
    refine ⟨by omega, ?_⟩
    rw [show N-t = d*(N/d) - (t-N % d) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) g
  · rintro ⟨h,g⟩
    have he : N-t ≤ d*(N/d) := by
      obtain ⟨k,hk⟩ := g
      rw [hk]
      exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega))
    refine ⟨⟨by omega, ?_⟩,by omega⟩
    rw [show t-N % d = d*(N/d) - (N-t) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) g
theorem composite (t : ℕ) (ht : t ≤ N) (h : 2 ≤ t) :
    (∃ d, 2 ≤ d ∧ d < 2 + 2^10 ∧ 2*d ≤ t ∧ d ∣ t) ↔ ¬ Nat.Prime t := by
  constructor
  · rintro ⟨d,a,_,b,c⟩
    exact Nat.not_prime_of_dvd_of_lt c a (by omega)
  · intro hn
    have hd := (Nat.minFac_prime (show t ≠ 1 by omega)).two_le
    have hs := Nat.minFac_sq_le_self (by omega : 0 < t) hn
    have hu : t.minFac < 2 + 2^10 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      unfold N at ht
      omega
    refine ⟨_,hd,hu,?_,Nat.minFac_dvd t⟩
    rw [pow_two] at hs
    exact (Nat.mul_le_mul_right _ hd).trans hs

theorem bit_P (t : ℕ) (ht : t < N) :
    P.testBit t = true ↔ 3 ≤ t ∧ Nat.Prime t := by
  rw [P, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, (bit_ones N t).mpr ht]
  simp only [Bool.true_and, Bool.true_bne, Bool.not_eq_true', Bool.or_eq_false_iff]
  have e : (sieve front 10 2).testBit t = true ↔
      ∃ d, 2 ≤ d ∧ d < 2 + 2^10 ∧ 2*d ≤ t ∧ d ∣ t := by
    rw [bit_sieve]
    exact exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => bit_front d t hd ht.le
  simp only [← Bool.not_eq_true, bit_ones, e]
  by_cases h : 3 ≤ t
  · rw [composite t ht.le (by omega)]
    simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem bit_Q (t : ℕ) (ht : t < N) :
    Q.testBit t = true ↔ Nat.Prime (N-t) := by
  rw [Q, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, (bit_ones N t).mpr ht,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  have e : (sieve back 10 2).testBit t = true ↔
      ∃ d, 2 ≤ d ∧ d < 2 + 2^10 ∧ 2*d ≤ N-t ∧ d ∣ N-t := by
    rw [bit_sieve]
    exact exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => bit_back d t hd ht.le
  simp only [Bool.true_and, Bool.true_bne, Bool.not_eq_true', Bool.or_eq_false_iff]
  simp only [
    ← Bool.not_eq_true, decide_eq_true_eq, e]
  by_cases h : 2 ≤ N-t
  · rw [composite _ (by omega) h]
    simp [show N-1 ≠ t by omega]
  · simp [show N-t = 1 by omega, show N-1 = t by omega, Nat.not_prime_one]
theorem scan_step (k x : ℕ) :
    scan k x ^^^ (scan k x <<< 1) = x ^^^ (x <<< 2^k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let w := scan k x
    let d := 2^k
    change (w ^^^ (w <<< d)) ^^^ ((w ^^^ (w <<< d)) <<< 1) = _
    rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm d, Nat.shiftLeft_add]
    calc
      _ = (w ^^^ (w <<< 1)) ^^^ ((w ^^^ (w <<< 1)) <<< d) := by
        rw [Nat.shiftLeft_xor_distrib]
        ac_rfl
      _ = _ := by
        unfold w d
        rw [ih, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, pow_succ, Nat.mul_two,
          Nat.xor_assoc, ← Nat.xor_assoc (x <<< 2^k), Nat.xor_self, Nat.zero_xor]

def ct (x t : ℕ) := ((Finset.range t).filter fun j => x.testBit j = true).card

theorem ct_step (x t : ℕ) : ct x (t+1) = ct x t + if x.testBit t then 1 else 0 := by
  simp only [ct, Finset.range_add_one, Finset.filter_insert]
  split <;> simp

theorem bit_pref (x t : ℕ) (ht : t ≤ N) :
    (pref x).testBit t = true ↔ ct x t % 2 = 1 := by
  have bp (j : ℕ) (hj : j ≤ N) :
      (pref x).testBit j = ((scan 20 x) <<< 1).testBit j := by
    rw [pref, Nat.testBit_and, (bit_ones _ _).mpr (by omega), Bool.and_true]
  induction t with
  | zero => simp [bp 0 ht, ct]
  | succ t ih =>
    have h := congrArg (fun z : ℕ => z.testBit t) (scan_step 20 x)
    have hl : t < 2^20 := by unfold N at ht; omega
    change (_ ^^^ _ : ℕ).testBit t = (_ ^^^ _ : ℕ).testBit t at h
    rw [Nat.testBit_xor, Nat.testBit_xor, ← bp t (by omega), Nat.testBit_shiftLeft x,
      decide_eq_false (Nat.not_le.mpr hl), Bool.false_and] at h
    rw [bp _ ht, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
      Nat.add_sub_cancel, ct_step]
    specialize ih (by omega)
    cases he : (pref x).testBit t <;> cases hf : x.testBit t <;>
      cases hg : (scan 20 x).testBit t <;> simp [he,hf,hg] at h ih ⊢ <;> omega

theorem ct_half (x t : ℕ) (ht : t ≤ N) : ct (half x) t = ct x t / 2 := by
  induction t with
  | zero => simp [ct]
  | succ t ih =>
    rw [ct_step, ih (by omega), ct_step, half, Nat.testBit_and]
    simp only [Bool.and_eq_true, bit_pref x t (by omega)]
    by_cases e : x.testBit t = true <;> simp [e]; split_ifs <;> omega

theorem count_eq (x k : ℕ) (hk : ct x N < 2^k) : count k x = ct x N := by
  induction k generalizing x with
  | zero => rw [count]; omega
  | succ k ih =>
    rw [pow_succ] at hk
    rw [count, ih _ (by rw [ct_half _ _ le_rfl]; omega), ct_half _ _ le_rfl, Nat.and_one_is_mod]
    have h := bit_pref x N le_rfl
    have hb := Nat.testBit_shiftRight (i := N) (j := 0) (pref x)
    rw [Nat.add_zero] at hb
    rw [← hb, Nat.testBit_zero, decide_eq_true_eq] at h
    omega
theorem bounded (x : ℕ) : count 20 x = ct x N := by
  apply count_eq
  unfold ct
  apply lt_of_le_of_lt (Finset.card_filter_le _ _)
  rw [Finset.card_range]
  unfold N
  omega

theorem totals : ∀ i : Fin 4, count 20 (poss i.val) = count 20 (negs i.val) := by
  decide +kernel

def rank (p : ℕ) := ((Finset.Ico 3 p).filter Nat.Prime).card
theorem prime_ct (t : ℕ) (ht : t ≤ N) : ct P t = rank t := by
  unfold ct rank
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  by_cases hj : j < t
  · rw [bit_P j (by omega)]
    tauto
  · tauto

theorem residue (d s p : ℕ) (hd : 0 < d) (hs : s < d) (hp : p < N) :
    (row d <<< s).testBit p = true ↔ p % d = s := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bit_row _ _ hd (by omega)]
  constructor
  · rintro ⟨h,k⟩
    rw [← Nat.sub_add_cancel h, Nat.add_mod, Nat.mod_eq_zero_of_dvd k, zero_add,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs]
  · intro h
    have := Nat.mod_add_div p d
    rw [h] at this
    exact ⟨by omega, ⟨p/d,by omega⟩⟩

theorem active_iff (i : Fin 4) (p : ℕ) (hp : p < N) :
    (active i.val).testBit p = true ↔
    (3 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (N-p)) ∧ p/2 % 4 = i.val ∧
      p/8 % 2 = 1 ∧ rank p % 2 = 1 := by
  simp only [active, Nat.testBit_and, Bool.and_eq_true, bit_P p hp, bit_Q p hp,
    bit_pref P p hp.le, prime_ct p hp.le, residue 16 (2*i.val+9) p (by omega) (by omega) hp,
    residue 8 (2*i.val+1) p (by omega) (by omega) hp]
  constructor
  · rintro ⟨⟨⟨⟨⟨h,a⟩,b⟩,c⟩,e⟩,f⟩
    exact ⟨⟨h,a,b⟩,by omega,by omega,c⟩
  · rintro ⟨⟨h,a,b⟩,c,e,f⟩
    have := a.eq_two_or_odd
    exact ⟨⟨⟨⟨⟨h,a⟩,b⟩,f⟩,by omega⟩,by omega⟩
def X (j : Fin 4) : ℂ := if j.val % 2 = 1 then if j.val = 3 then -1 else 1 else 0
def val (x p : ℕ) : ℂ := if x.testBit p then 1 else 0

theorem term (i : Fin 4) (p : ℕ) (hp : p < N) :
    (if 3 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (N-p) then
      if p/2 % 4 = i.val then
        X ⟨p/8 % 4, Nat.mod_lt _ (by decide)⟩ * X ⟨rank p % 4, Nat.mod_lt _ (by decide)⟩
      else 0 else 0) = val (poss i.val) p - val (negs i.val) p := by
  have ha := active_iff i p hp
  by_cases h : (active i.val).testBit p = true
  · obtain ⟨g,r,u,v⟩ := ha.mp h
    have ho := g.2.1.eq_two_or_odd
    have f := g.1
    have e : (row 32 <<< (2*i.val+25)).testBit p = true ↔ p/8 % 4 = 3 := by
      rw [residue _ _ _ (by omega) (by omega) hp]
      omega
    have b : (pref (half P)).testBit p = true ↔ rank p % 4 = 3 := by
      rw [bit_pref _ _ hp.le, ct_half _ _ hp.le, prime_ct _ hp.le]
      omega
    rw [ite_eq_left g, ite_eq_left r]
    simp only [X, show p/8 % 4 % 2 = 1 by omega, show rank p % 4 % 2 = 1 by omega,
      ite_true, val, poss, negs, signBits, Nat.testBit_xor, Nat.testBit_and, h]
    cases h₁ : (pref (half P)).testBit p <;> cases h₂ : (row 32 <<< (2*i.val+25)).testBit p <;>
      simp [h₁,h₂] at e b <;> simp [e,b]
  · have hn := mt ha.mpr h
    simp only [val, poss, negs, Nat.testBit_xor, Nat.testBit_and, Bool.eq_false_iff.mpr h]
    simp
    intro a b c r
    by_cases u : p/8 % 2 = 1
    · right
      have v : rank p % 2 ≠ 1 := by
        intro hv
        exact hn ⟨⟨a,b,c⟩,r,u,by omega⟩
      simp [X,v]
    · left
      simp [X,u]

theorem total_val (x : ℕ) : (∑ p ∈ Finset.range N, val x p) = (ct x N : ℂ) := by
  unfold val ct
  rw [← Finset.sum_filter, Finset.sum_const]
  simp

theorem vanish (i : Fin 4) :
    (∑ p ∈ (Finset.Ico 3 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (N-p)),
      if p/2 % 4 = i.val then
        X ⟨p/8 % 4, Nat.mod_lt _ (by decide)⟩ * X ⟨rank p % 4, Nat.mod_lt _ (by decide)⟩ else 0) = 0 := by
  have hs : (Finset.Ico 3 N).filter (fun p => Nat.Prime p ∧ Nat.Prime (N-p)) =
      (Finset.range N).filter (fun p => 3 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (N-p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    tauto
  rw [hs, Finset.sum_filter]
  trans ∑ p ∈ Finset.range N, (val (poss i.val) p - val (negs i.val) p)
  · exact Finset.sum_congr rfl fun p hp => term i p (Finset.mem_range.mp hp)
  · rw [Finset.sum_sub_distrib, total_val, total_val, ← bounded, ← bounded, totals i, sub_self]

end QCert

theorem Conjectures.Cuts.Refute3971b0715806edeadbdf3f40 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let S := (Finset.Ico 3 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let r := fun p : ℕ => ((Finset.Ico 3 p).filter Nat.Prime).card
      ∀ x : Fin 4 → ℂ,
        (∀ i : Fin 4, (∑ p ∈ S, if p/2 % 4 = i.val then
          x ⟨p/8 % 4, Nat.mod_lt _ (by decide)⟩ * x ⟨r p % 4, Nat.mod_lt _ (by decide)⟩ else 0) = 0) →
        ∀ j, x j = 0) := by
  intro h
  have hz := h QCert.N (by unfold QCert.N; omega) ⟨524190, by unfold QCert.N; omega⟩ QCert.X QCert.vanish 1
  have hu : QCert.X 1 = 1 := by simp [QCert.X]
  exact one_ne_zero (hu.symm.trans hz)
