import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
Each 18-bit field of the product counts decompositions of 2*k+2.
The prime bank drops even the primes up to 449. The other bank drops
1 and all odd multiples of 3, 5, 7, 9, 11, 13 throughout the range.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Finite
open Finset


set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def pack (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, 2^(w*i)*f i

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma pack_succ (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = 2^w * pack w n (fun i => f (i+1)) + f 0 := by
  simp only [pack, sum_range_succ', Nat.mul_zero, pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma pack_bit (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w)
    (k r : ℕ) (hr : r < w) :
    (pack w n f).testBit (w*k+r) = if k < n then (f k).testBit r else false := by
  induction n generalizing k f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases k with
    | zero => simp [hr]
    | succ k =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show w*k+w+r-w = w*k+r by omega,
        ih _ (fun i => hf (i+1)) k]
      simp

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def ones (w n : ℕ) := (2^(w*n)-1) / (2^w-1)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma ones_pack (w n : ℕ) (hw : 0 < w) : ones w n = pack w n (fun _ => 1) := by
  have h : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  simp only [ones, pack, pow_mul, mul_one]
  rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma ones_hit (w n k : ℕ) (hw : 0 < w) (hk : k < n) :
    (ones w n).testBit (w*k) = true := by
  rw [ones_pack w n hw, ← Nat.add_zero (w*k), pack_bit w n _
    (fun _ => Nat.one_lt_two_pow (by omega)) k 0 hw, ite_eq_left hk]
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def multiples (d n : ℕ) := ones (18*d) (n/d+1) * 2^(18*(d/2))

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma multiple_hit (a n i : ℕ) (hi : i < n) (hd : 2*a+3 ∣ 2*i+1) :
    (multiples (2*a+3) n).testBit (18*i) = true := by
  obtain ⟨u, hu⟩ := hd
  have ho : u % 2 = 1 := by
    have h := congrArg (fun x : ℕ => x % 2) hu
    rw [Nat.mul_mod (2*a+3) u, show (2*a+3) % 2 = 1 by omega, one_mul, Nat.mod_mod] at h
    omega
  obtain ⟨j, rfl⟩ : ∃ j, u = 2*j+1 := ⟨u/2, by omega⟩
  have hi' : i = (2*a+3)*j+(2*a+3)/2 := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (2*a+3) 2, mul_assoc 2] at hu
    omega
  have hj : j < n/(2*a+3)+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    omega
  rw [multiples, Nat.testBit_mul_two_pow, decide_eq_true (by omega), Bool.true_and,
    show 18*i-18*((2*a+3)/2) = 18*(2*a+3)*j by rw [mul_assoc]; omega]
  exact ones_hit _ _ _ (by omega) hj

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def block (n : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun a acc => multiples (2*a+3) n ||| acc) 1

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma block_zero (n : ℕ) (l : List ℕ) : (block n l).testBit 0 = true := by
  induction l with
  | nil => simp [block]
  | cons a l ih => simp only [block, List.foldr_cons, Nat.testBit_or] at *; simp [ih]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma block_hit (n i a : ℕ) (hi : i < n) (hd : 2*a+3 ∣ 2*i+1)
    (l : List ℕ) (ha : a ∈ l) : (block n l).testBit (18*i) = true := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [block, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Or.inl (multiple_hit _ _ _ hi hd)
    · exact Or.inr (ih h)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def bank (n s : ℕ) := ones 18 n &&& (ones 18 n ^^^ block n (List.range s))
set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def entry (n s i : ℕ) : ℕ := ((bank n s).testBit (18*i)).toNat

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma entry_small (n s i : ℕ) : entry n s i < 2^18 := by
  unfold entry
  cases (bank n s).testBit (18*i) <;> decide

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma bank_pack (n s : ℕ) : bank n s = pack 18 n (entry n s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  obtain ⟨k,r,hr,rfl⟩ : ∃ k r, r < 18 ∧ j = 18*k+r :=
    ⟨j/18, j % 18, by omega, by omega⟩
  rw [pack_bit _ _ _ (entry_small n s) k r hr]
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    by_cases h : r = 0
    · subst r
      simp only [Nat.add_zero, entry]
      cases (bank n s).testBit (18*k) <;> decide
    · rw [bank, Nat.testBit_and, ones_pack _ _ (by decide),
        pack_bit _ _ _ (fun _ => by decide) k r hr, ite_eq_left hk]
      have h1 : Nat.testBit 1 r = false :=
        Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
      rw [h1, Bool.false_and]
      unfold entry
      cases (bank n s).testBit (18*k) <;> simp [h1]
  · rw [ite_eq_right hk, bank, Nat.testBit_and, ones_pack _ _ (by decide),
      pack_bit _ _ _ (fun _ => by decide) k r hr, ite_eq_right hk, Bool.false_and]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma entry_sound {n s i : ℕ} (hi : i < n) (he : entry n s i ≠ 0) :
    0 < i ∧ 2*s+3 ≤ (2*i+1).minFac := by
  have hb : (block n (List.range s)).testBit (18*i) = false := by
    simp only [entry, bank, Nat.testBit_and, Nat.testBit_xor, ones_hit 18 n i (by decide) hi] at he
    cases h : (block n (List.range s)).testBit (18*i)
    · rfl
    · rw [h] at he; contradiction
  have hpos : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega, Nat.mul_zero, block_zero] at hb
    contradiction
  refine ⟨hpos, ?_⟩
  have hp := Nat.minFac_prime (show 2*i+1 ≠ 1 by omega)
  have hd := Nat.minFac_dvd (2*i+1)
  have ht : (2*i+1).minFac ≠ 2 := by
    intro h
    rw [h] at hd
    omega
  have ho := hp.odd_of_ne_two ht
  obtain ⟨u, hu⟩ := ho
  have hge := hp.two_le
  obtain ⟨a, ha⟩ : ∃ a, (2*i+1).minFac = 2*a+3 := ⟨u-1, by omega⟩
  rw [ha] at hd ⊢
  by_contra! h
  rw [block_hit n i a hi hd _ (List.mem_range.mpr (by omega))] at hb
  contradiction

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def indices (n s : ℕ) := (range n).filter (fun i => entry n s i ≠ 0)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma bank_eq (n s : ℕ) : bank n s = ∑ i ∈ indices n s, 2^(18*i) := by
  rw [bank_pack, pack, indices, sum_filter]
  apply sum_congr rfl
  intro i _
  unfold entry
  cases (bank n s).testBit (18*i) <;> simp

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def pairs (A B : ℕ) := indices A 224 ×ˢ indices B 6
set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def diag (A B k : ℕ) := (pairs A B).filter (fun z => z.1 + z.2 = k)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma pair_mem {A B : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairs A B) :
    (z.1 < A ∧ entry A 224 z.1 ≠ 0) ∧
    (z.2 < B ∧ entry B 6 z.2 ≠ 0) := by
  simp only [pairs, mem_product, indices, mem_filter, mem_range] at hz
  exact hz

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma convolution (A B : ℕ) :
    bank A 224 * bank B 6 = pack 18 (A+B) (fun k => (diag A B k).card) := by
  have h : ∀ z ∈ pairs A B, z.1+z.2 ∈ range (A+B) := by
    intro z hz
    obtain ⟨⟨hi,_⟩,hj,_⟩ := pair_mem hz
    rw [mem_range]
    omega
  have hh := sum_fiberwise_of_maps_to' (g := fun z : ℕ × ℕ => z.1+z.2) h
    (fun k => (2 : ℕ)^(18*k))
  rw [bank_eq, bank_eq, pack]
  refine Eq.trans ?_ (hh.symm.trans ?_)
  · rw [pairs, sum_product, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← pow_add, Nat.mul_add]
  · apply sum_congr rfl
    intro k _
    rw [sum_const, smul_eq_mul, mul_comm]
    rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma inj_diag (A B k : ℕ) : Set.InjOn Prod.fst (diag A B k : Set (ℕ × ℕ)) := by
  intro x hx y hy h
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  exact Prod.ext h (by omega)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma diag_bound (A B k : ℕ) : (diag A B k).card ≤ A := by
  refine le_trans ?_ (card_range A).le
  refine card_le_card_of_injOn _ ?_ (inj_diag A B k)
  intro z hz
  exact mem_range.mpr (pair_mem (mem_filter.mp hz).1).1.1

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma diag_sound (A B n k : ℕ) (hA : A ≤ 100000) (he : n = 2*k + 2) (hn : n ≤ 442414) :
    (diag A B k).card ≤ ((Icc 2 (n-2)).filter
      (fun p => Nat.Prime p ∧ n < (Nat.minFac (n-p))^5)).card := by
  apply card_le_card_of_injOn (fun z => 2*z.1+1)
  · intro z hz
    obtain ⟨hz',hk⟩ := mem_filter.mp hz
    obtain ⟨⟨hi,ei⟩,hj,ej⟩ := pair_mem hz'
    obtain ⟨ip,im⟩ := entry_sound hi ei
    obtain ⟨jp,jm⟩ := entry_sound hj ej
    dsimp only
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · by_contra np
      have hm := Nat.minFac_sq_le_self (by omega) np
      have hb := Nat.pow_le_pow_left im 2
      omega
    · rw [show n-(2*z.1+1) = 2*z.2+1 by omega]
      exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_left jm 5)
  · intro x hx y hy h
    exact inj_diag A B k hx hy (by dsimp at h; omega)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
def check (A B a b c : ℕ) : Bool :=
  let x := bank A 224 * bank B 6 + ones 18 (A+B) * (131072-c)
  let mask := 2^(18*a) * (ones 18 (b-a) * 2^17)
  (x &&& mask) == mask

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma checked_lower {A B a b c k : ℕ} (hA : A ≤ 100000) (ha : a ≤ k) (hb : k < b)
    (hk : k < (A+B)) (hc : c ≤ 131072) (h : check A B a b c = true) :
    c ≤ (diag A B k).card := by
  have hm : (2^(18*a) * (ones 18 (b-a) * 2^17)).testBit (18*k+17) = true := by
    rw [Nat.testBit_two_pow_mul, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_mul_two_pow, decide_eq_true (by omega), Bool.true_and,
      show 18*k+17-18*a-17 = 18*(k-a) by omega]
    exact ones_hit _ _ _ (by decide) (by omega)
  have hp : bank A 224 * bank B 6 + ones 18 (A+B) * (131072-c) =
      pack 18 (A+B) (fun i => (diag A B i).card + (131072-c)) := by
    rw [convolution, ones_pack _ _ (by decide)]
    simp only [pack, mul_one, sum_mul, mul_add, sum_add_distrib]
  have hl : ∀ i, (diag A B i).card + (131072-c) < 2^18 := by
    intro i
    have := diag_bound A B i
    omega
  unfold check at h
  have hh := congrArg (fun x : ℕ => x.testBit (18*k+17)) (eq_of_beq h)
  rw [Nat.testBit_and, hm, Bool.and_true, hp, pack_bit _ _ _ hl k 17 (by decide),
    ite_eq_left hk] at hh
  by_contra! h'
  rw [Nat.testBit_lt_two_pow (by omega)] at hh
  contradiction

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
theorem verified :
    check 100000 221207 4999 8191 194 = true ∧
    check 100000 221207 8191 16383 335 = true ∧
    check 100000 221207 16383 32767 583 = true ∧
    check 100000 221207 32767 65535 1024 = true ∧
    check 100000 221207 65535 131071 1815 = true ∧
    check 100000 221207 131071 221207 2731 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
lemma band {n k a b c r : ℕ} (he : n = 2*k+2) (ha : a ≤ k) (hb : k < b)
    (hmax : b ≤ 221207) (hc : c ≤ 131072) (hr : 2^r ≤ n)
    (hm : 4*b ≤ c*r^2) (h : check 100000 221207 a b c = true) :
    2*n ≤ (diag 100000 221207 k).card * (Nat.log 2 n)^2 := by
  have hl := Nat.le_log_of_pow_le (by decide) hr
  exact (show 2*n ≤ 4*b by omega).trans (hm.trans (Nat.mul_le_mul
    (checked_lower (by decide) ha hb (by omega) hc h) (Nat.pow_le_pow_left hl 2)))

set_option maxRecDepth 1024 in
set_option maxHeartbeats 220000 in
theorem finite_lower (n : ℕ) (lo : 10000 ≤ n) (hi : n ≤ 442414) (even : Even n) :
    let S := (Finset.Icc 2 (n - 2)).filter (fun p => Nat.Prime p ∧ n < (Nat.minFac (n - p)) ^ 5)
    2 * n ≤ S.card * (Nat.log 2 n) ^ 2 := by
  obtain ⟨m,hm⟩ := even
  have he : n = 2*(m-1)+2 := by omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ (diag_sound 100000 221207 _ _ (by decide) he hi))
  obtain ⟨h13,h14,h15,h16,h17,h18⟩ := verified
  by_cases b13 : n < 16384
  · exact band (r := 13) he (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) h13
  by_cases b14 : n < 32768
  · exact band (r := 14) he (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) h14
  by_cases b15 : n < 65536
  · exact band (r := 15) he (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) h15
  by_cases b16 : n < 131072
  · exact band (r := 16) he (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) h16
  by_cases b17 : n < 262144
  · exact band (r := 17) he (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) h17
  exact band (r := 18) he (by omega) (by omega) (by decide) (by decide) (by omega) (by decide) h18

end Conjectures.Goldbach.GmxRoughFifthMass.Finite
