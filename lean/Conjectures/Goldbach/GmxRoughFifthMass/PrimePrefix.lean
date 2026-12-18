import Conjectures.Goldbach.GmxRoughFifthMass.DirectedReal

/-!
A bitset sieve of Eratosthenes with no input table. A geometric sum marks
a whole progression and the progression for d starts at 2d, preserving d
itself. A binary traversal skips empty blocks and enumerates the remaining
bits in increasing order. Both the bitset and the list have specifications
for arbitrary cutoffs.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.PrimePrefix
open Finset

def ones (d k : ℕ) := (2^(d*k)-1)/(2^d-1)

private theorem ones_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ones d k = ∑ i ∈ range k, (2^d)^i := by
  have hp : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  rw [ones, pow_mul, ← geom_sum_mul_of_one_le hp.le, Nat.mul_div_cancel _ (by omega)]

private theorem ones_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (ones d k).testBit j = true ↔ ∃ i < k, j = d*i := by
  induction k generalizing j with
  | zero => simp [ones]
  | succ k ih =>
    have hrec : ones d (k+1) = 2^d * ones d k + 1 := by
      rw [ones_sum hd, ones_sum hd, geom_sum_succ]
    rw [hrec, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne')]
    split
    · next hj =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · exact fun h => ⟨0, Nat.succ_pos _, by simpa only [Nat.mul_zero]⟩
      · rintro ⟨_|i, _, hi⟩
        · simpa only [Nat.mul_zero] using hi
        · rw [Nat.mul_succ] at hi
          omega
    · next hj =>
      rw [ih]
      constructor
      · rintro ⟨i, hi, he⟩
        exact ⟨i+1, Nat.succ_lt_succ hi, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨_|i, hi, he⟩
        · rw [Nat.mul_zero] at he
          omega
        · rw [Nat.mul_succ] at he
          exact ⟨i, by omega, by omega⟩

def strike (N d : ℕ) := ones d (N/d+1) <<< (2*d)

theorem strike_bit {d N p : ℕ} (hd : 0 < d) (hp : p ≤ N) :
    (strike N d).testBit p = true ↔ d < p ∧ d ∣ p := by
  rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, ones_bit hd]
  constructor
  · rintro ⟨h, i, _, hi⟩
    refine ⟨by omega, i+2, ?_⟩
    rw [Nat.mul_add, Nat.mul_two]
    omega
  · rintro ⟨hlt, hdiv⟩
    have he := Nat.mul_div_cancel' hdiv
    have htwo : 2 ≤ p/d := by
      by_contra! h
      have hu := Nat.mul_le_mul_left d (show p/d ≤ 1 by omega)
      rw [Nat.mul_one, he] at hu
      omega
    have hm := Nat.mul_le_mul_left d htwo
    rw [he, Nat.mul_two] at hm
    refine ⟨by omega, p/d-2, ?_, ?_⟩
    · have h := Nat.div_le_div_right (c := d) hp
      omega
    · rw [Nat.mul_sub_left_distrib, he, Nat.mul_two]
      omega

def cover (N : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun i bits => strike N (i+2) ||| bits) (2^3-1)

private theorem cover_bit {N p : ℕ} (hp : p ≤ N) (l : List ℕ) :
    (cover N l).testBit p = true ↔ p < 3 ∨ ∃ i ∈ l, i+2 < p ∧ i+2 ∣ p := by
  induction l with
  | nil =>
    rw [cover, List.foldr_nil, Nat.testBit_two_pow_sub_one]
    simp
  | cons i l ih =>
    rw [cover, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, strike_bit (by omega) hp]
    change _ ∨ (cover N l).testBit p = true ↔ _
    rw [ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    tauto

def sieve (N : ℕ) : ℕ :=
  let all := 2^(N+1)-1
  all &&& (all ^^^ cover N (List.range (N.sqrt-1)))

theorem sieve_spec (N p : ℕ) :
    (sieve N).testBit p = true ↔ 3 ≤ p ∧ p ≤ N ∧ p.Prime := by
  simp only [sieve, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hp : p ≤ N
  · rw [decide_eq_true (show p < N+1 by omega), Bool.true_and, Bool.true_xor,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, cover_bit hp]
    constructor
    · intro h
      have h3 : 3 ≤ p := le_of_not_gt (fun hlt => h (Or.inl hlt))
      refine ⟨h3, hp, ?_⟩
      by_contra hn
      have hpr := Nat.minFac_prime (show p ≠ 1 by omega)
      have h2 := hpr.two_le
      have hs : p.minFac ≤ N.sqrt := Nat.le_sqrt.mpr (by
        rw [← sq]
        exact (Nat.minFac_sq_le_self (by omega) hn).trans hp)
      have hlt : p.minFac < p := (Nat.minFac_le (by omega : 0 < p)).lt_of_ne (by
        intro he
        apply hn
        rw [← he]
        exact hpr)
      apply h
      right
      refine ⟨p.minFac-2, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel h2]
      exact ⟨hlt, Nat.minFac_dvd p⟩
    · rintro ⟨h3, _, hpr⟩ (h|⟨i, _, hi, hd⟩)
      · omega
      · exact (Nat.prime_def_lt'.mp hpr).2 _ (by omega) hi hd
  · rw [decide_eq_false (show ¬p < N+1 by omega), Bool.false_and]
    simp [hp]

/-- Handle a block of width 2^d with base a, prepending to the given list. -/
def decode : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, a, bits, rest => if bits % 2 == 1 then a :: rest else rest
  | d+1, a, bits, rest =>
    if bits == 0 then rest else
    let w := 2^d
    decode d a (bits % 2^w) (decode d (a+w) (bits >>> w) rest)

def digits (d a bits : ℕ) := decode d a bits []

private theorem decode_append (d a bits : ℕ) (rest : List ℕ) :
    decode d a bits rest = decode d a bits [] ++ rest := by
  induction d generalizing a bits rest with
  | zero => rw [decode, decode]; split <;> rfl
  | succ d ih =>
    rw [decode, decode]
    split
    · rfl
    · dsimp only
      rw [ih a _ (decode _ _ _ rest), ih a _ (decode _ _ _ []), ih _ _ rest, List.append_assoc]

private theorem digits_succ (d a bits : ℕ) :
    digits (d+1) a bits =
    if bits == 0 then [] else
      digits d a (bits % 2^(2^d)) ++ digits d (a+2^d) (bits >>> (2^d)) := by
  simp only [digits, decode]
  split
  · rfl
  · exact decode_append _ _ _ _

theorem mem_digits (d a bits p : ℕ) :
    p ∈ digits d a bits ↔ a ≤ p ∧ p < a+2^d ∧ bits.testBit (p-a) = true := by
  induction d generalizing a bits with
  | zero =>
    simp only [digits, decode, pow_zero, beq_iff_eq]
    by_cases he : p = a
    · subst p
      simp [Nat.testBit_zero]
    · split <;> simp [he] <;> omega
  | succ d ih =>
    rw [digits_succ]
    split
    · next h =>
      rw [beq_iff_eq] at h
      simp [h]
    · rw [List.mem_append, ih, ih, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        Bool.and_eq_true, decide_eq_true_iff, pow_succ]
      generalize 2^d = w
      constructor
      · rintro (⟨hl,hu,_,hb⟩ | ⟨hl,hu,hb⟩)
        · exact ⟨hl, by omega, hb⟩
        · rw [show w+(p-(a+w)) = p-a by omega] at hb
          exact ⟨by omega, by omega, hb⟩
      · rintro ⟨hl,hu,hb⟩
        rcases lt_or_ge p (a+w) with h|h
        · exact Or.inl ⟨hl,h,by omega,hb⟩
        · rw [show w+(p-(a+w)) = p-a by omega]
          exact Or.inr ⟨h,by omega,hb⟩

theorem sorted_digits (d a bits : ℕ) : (digits d a bits).Pairwise (· < ·) := by
  induction d generalizing a bits with
  | zero => simp only [digits, decode]; split <;> simp
  | succ d ih =>
    rw [digits_succ]
    split
    · simp
    · refine List.pairwise_append.mpr ⟨ih _ _, ih _ _, ?_⟩
      intro p hp q hq
      exact ((mem_digits _ _ _ _).mp hp).2.1.trans_le ((mem_digits _ _ _ _).mp hq).1

/-- The odd primes through N, closed at the upper endpoint. -/
def through (N : ℕ) : List ℕ := digits (N.log2+1) 0 (sieve N)

theorem mem_through {N p : ℕ} : p ∈ through N ↔ 3 ≤ p ∧ p ≤ N ∧ p.Prime := by
  rw [through, mem_digits, Nat.zero_add, Nat.sub_zero, sieve_spec]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, h.2.1.trans_lt Nat.lt_log2_self, h⟩⟩

theorem through_sorted (N : ℕ) : (through N).Pairwise (· < ·) := sorted_digits _ _ _
theorem through_nodup (N : ℕ) : (through N).Nodup := (through_sorted N).nodup

theorem through_finset (N : ℕ) : (through N).toFinset = (Icc 3 N).filter Nat.Prime := by
  ext p
  rw [List.mem_toFinset, mem_through, mem_filter, mem_Icc, and_assoc]

theorem through_filter {M N : ℕ} (h : M ≤ N) :
    (through N).filter (· ≤ M) = through M := by
  refine List.Pairwise.eq_of_mem_iff ((through_sorted N).filter _) (through_sorted M) ?_
  intro p
  rw [List.mem_filter, mem_through, mem_through, decide_eq_true_iff]
  exact ⟨fun ⟨⟨h3,_,hp⟩,hl⟩ => ⟨h3,hl,hp⟩, fun ⟨h3,hl,hp⟩ => ⟨⟨h3,hl.trans h,hp⟩,hl⟩⟩

def primes : List ℕ := through 100000

theorem mem_primes {p : ℕ} : p ∈ primes ↔ 3 ≤ p ∧ p ≤ 100000 ∧ p.Prime := mem_through

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 40000 in
theorem length_primes : primes.length = 9591 := by decide +kernel

theorem prime_prefix_ok :
    primes.Pairwise (· < ·) ∧ primes.length = 9591 ∧
    ∀ p : ℕ, p ∈ primes ↔ 3 ≤ p ∧ p ≤ 100000 ∧ p.Prime :=
  ⟨through_sorted _, length_primes, fun _ => mem_primes⟩

end Conjectures.Goldbach.GmxRoughFifthMass.PrimePrefix
