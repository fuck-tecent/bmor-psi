import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

namespace HalfCycle

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2

def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega

theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def lane (x j : ℕ) := (x >>> j) &&& repMask 20 15

theorem lane_bit (x j i : ℕ) : (lane x j).testBit i = true ↔
    x.testBit (j+i) = true ∧ 20 ∣ i ∧ i < 655360 := by
  simp only [lane, Nat.testBit_and, Nat.testBit_shiftRight, testBit_repMask 20 (by omega),
    Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem lane_push (x p j : ℕ) (hx : x < 2^p) (hp : p < 524288) (hj : j < 20) :
    lane (x ||| 2^p) j = lane x j + if p % 20 = j then 2^(p-p % 20) else 0 := by
  split
  next h =>
    have lt : lane x j < 2^(p-p % 20) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      apply Bool.eq_false_iff.mpr
      intro he
      have hb := (lane_bit _ _ _).mp he
      have hle : p ≤ j+i := by omega
      have hl := Nat.pow_le_pow_right (n := 2) (by omega) hle
      have := Nat.ge_two_pow_of_testBit hb.1
      omega
    rw [← Nat.or_two_pow_eq_add_of_lt lt]
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [lane_bit, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hi : x.testBit (j+i) = true <;> simp only [hi, true_or, false_or, true_and, false_and, Bool.false_eq_true] <;> omega
  next h =>
    rw [Nat.add_zero]
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [lane_bit, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hbit,hdiv,hlt⟩
      rcases hbit with hbit|he
      · exact ⟨hbit,hdiv,hlt⟩
      · omega
    · exact fun he => ⟨Or.inl he.1,he.2⟩

def tally (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally x j + lane x j

theorem tally_push (x p : ℕ) (hx : x < 2^p) (hp : p < 524288) :
    ∀ j ≤ 20, tally (x ||| 2^p) j = tally x j +
      if p % 20 < j then 2^(p-p % 20) else 0 := by
  intro j hj
  induction j with
  | zero => simp [tally]
  | succ j ih =>
    rw [tally, tally, lane_push x p j hx hp (by omega), ih (by omega)]
    split_ifs <;> omega

def weight (x : ℕ) := tally x 20 % 1048575

theorem weight_spec (s : Finset ℕ) (x b : ℕ) (hb : b ≤ 524288)
    (hs : ∀ i ∈ s, i < b) (hx : ∀ i, x.testBit i = true ↔ i ∈ s) :
    weight x = s.card := by
  induction b generalizing s x with
  | zero =>
    have hz : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hs i hi; omega)
    subst s
    have he : x = 0 := Nat.eq_of_testBit_eq (by intro i; simpa using hx i)
    subst x
    rfl
  | succ b ih =>
    by_cases hm : b ∈ s
    · let y := x % (2^b)
      have hy : ∀ i, y.testBit i = true ↔ i ∈ s.erase b := by
        intro i
        simp only [y, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, hx, Finset.mem_erase]
        have := hs i
        constructor
        · exact fun h => ⟨by omega,h.2⟩
        · rintro ⟨hne, hi⟩
          exact ⟨by have := hs i hi; omega, hi⟩
      have hlt : y < 2^b := Nat.mod_lt _ (Nat.two_pow_pos _)
      have he : x = y ||| 2^b := by
        apply Nat.eq_of_testBit_eq
        intro i
        apply Bool.eq_iff_iff.mpr
        simp only [hx, Nat.testBit_or, Bool.or_eq_true, hy, Finset.mem_erase,
          Nat.testBit_two_pow, decide_eq_true_eq]
        by_cases h : i = b <;> simp [h, hm, Ne.symm]
      have ht := ih (s.erase b) y (by omega) (by
        intro i hi
        obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
        have := hs i hi
        omega) hy
      have hcard : s.card ≤ b+1 := by
        simpa using Finset.card_le_card (show s ⊆ Finset.range (b+1) from
          fun i hi => Finset.mem_range.mpr (hs i hi))
      have hm1 : 2^(b-b % 20) % 1048575 = 1 := by
        rw [show b-b % 20 = 20*(b/20) by omega, pow_mul, Nat.pow_mod]
        rw [show 2^20 % 1048575 = 1 by rfl, one_pow]
        rfl
      unfold weight at *
      rw [he, tally_push y b hlt (by omega) 20 (by omega), ite_eq_left (by omega),
        Nat.add_mod, hm1, ht, Finset.card_erase_add_one hm, Nat.mod_eq_of_lt (by omega)]
    · exact ih s x (by omega) (by
        intro i hi
        have := hs i hi
        have : i ≠ b := fun he => hm (he ▸ hi)
        omega) hx
def span := 386120
def prs := ((1 <<< span) - 1) ^^^ ((compMask span 622 ||| 31) &&& ((1 <<< span) - 1))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem computed : weight prs = 32768 := by exact Eq.refl 32768

open Finset

theorem marked {t d : ℕ} (ht : t < span) (hd : 2 ≤ d) (hdv : d ∣ t) (hle : d < t) :
    (compRow span d).testBit t = true := by
  obtain ⟨q,hq⟩ := hdv
  have h2 : 2 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show q ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  have htd : 2*d ≤ t := by
    rw [hq, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ h2
  have hlarge : span < d * 2^(Nat.log 2 (span/d)+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by omega) _)
  rw [compRow, Nat.testBit_shiftLeft, testBit_repMask _ (by omega), Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨htd, Nat.dvd_sub ⟨q,hq⟩ (dvd_mul_left _ _), by omega⟩

theorem incl {d t : ℕ} (hd : 2 ≤ d) (h : (compRow span d).testBit t = true) :
    ∀ j, d ≤ j + 1 → (compMask span j).testBit t = true := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    rw [compMask, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le hj with he|hl
    · subst d
      exact Or.inr h
    · exact Or.inl (ih (by omega))

theorem prs_spec (p : ℕ) :
    prs.testBit p = true ↔ p < span ∧ 5 ≤ p ∧ p.Prime := by
  have hone : (1 <<< span : ℕ) = 2^span := by rw [Nat.shiftLeft_eq, one_mul]
  have h31 : (31 : ℕ) = 2^5 - 1 := by rfl
  unfold prs
  rw [hone, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    h31, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < span
  · by_cases h5 : p < 5
    · simp [hp,h5,show ¬ 5 ≤ p by omega]
    have he : (compMask span 622).testBit p = false ↔ Nat.Prime p := by
      constructor
      · intro hf
        by_contra hn
        have hd := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
        have hl : p.minFac < p := by
          rw [sq] at hsq
          have ht := Nat.mul_le_mul_left p.minFac hd
          omega
        have hb : p.minFac ≤ 623 := by
          by_contra! hn
          have := Nat.mul_le_mul hn hn
          rw [sq] at hsq
          unfold span at hp
          omega
        have := incl hd (marked hp hd (Nat.minFac_dvd _) hl) 622 hb
        simp [hf] at this
      · intro h
        exact Bool.eq_false_iff.mpr (fun hm => not_prime_of_testBit_compMask _ hm h)
    simp [hp,h5,show 5 ≤ p by omega,he]
  · simp [hp]

def primes (n : ℕ) := (range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def rk (S : Finset ℕ) (p : ℕ) := (S.filter (fun q => q < p)).card

theorem mem_primes {n p : ℕ} : p ∈ primes n ↔ p < n ∧ 5 ≤ p ∧ Nat.Prime p := by
  simp [primes]

theorem prefix_card : (primes span).card = 32768 := by
  rw [← computed]
  symm
  exact weight_spec _ prs span (by unfold span; omega)
    (fun _ hp => (mem_primes.mp hp).1) (by intro i; rw [prs_spec,mem_primes])

theorem prefix_rank {n p : ℕ} (hn : span ≤ n) (hp : p ∈ primes n) :
    rk (primes n) p < 32768 ↔ p < span := by
  rw [← prefix_card]
  constructor
  · intro h
    by_contra! hge
    have hs : primes span ⊆ (primes n).filter (fun q => q < p) := by
      intro q hq
      obtain ⟨hl, hh⟩ := mem_primes.mp hq
      exact mem_filter.mpr ⟨mem_primes.mpr ⟨by omega,hh⟩,by omega⟩
    exact (Nat.not_le.mpr h) (card_le_card hs)
  · intro h
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨p,mem_primes.mpr ⟨h,(mem_primes.mp hp).2⟩,by simp⟩
    intro q hq
    obtain ⟨hq,hl⟩ := mem_filter.mp hq
    exact mem_primes.mpr ⟨by omega,(mem_primes.mp hq).2⟩

def target := 8146675772
def size := 1819

def foldN {α : Type} (op : α → α → α) (f : ℕ → α) : ℕ → ℕ → α
  | 0, a => f a
  | h+1, a => op (foldN op f h (2*a)) (foldN op f h (2*a+1))

def entry (v i : ℕ) := (v >>> (19*i)) &&& 524287
def divisor (v i : ℕ) := ((v >>> (17*i)) &&& 131071) + 2

def bad (v : ℕ) :=
  foldN (· ||| ·) (fun i => shiftCompRow span target (divisor v i)) 11 0

def cover (v : ℕ) :=
  foldN (· ||| ·) (fun i => if i < size then 1 <<< entry v i else 0) 11 0

def product (v : ℕ) :=
  foldN (· * ·) (fun i => if i < size then target - entry v i else 1) 11 0

def increasing (v : ℕ) :=
  foldN (· && ·) (fun i => if i+1 < size then Nat.blt (entry v i) (entry v (i+1)) else true) 11 0

def block := foldN (· * ·) id 16 1

theorem bounds (a h : ℕ) :
    2^(h+1)*a = 2^h*(2*a) ∧ 2^(h+1)*(a+1) = 2^h*(2*a+1+1) := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add 2 a]
  simp [Nat.add_assoc]

theorem fold_or (f : ℕ → ℕ) (p h a : ℕ) :
    (foldN (· ||| ·) f h a).testBit p = true ↔
    ∃ i, 2^h*a ≤ i ∧ i < 2^h*(a+1) ∧ (f i).testBit p = true := by
  induction h generalizing a with
  | zero =>
    simp only [foldN,pow_zero,one_mul]
    constructor
    · exact fun he => ⟨a,le_rfl,by omega,he⟩
    · rintro ⟨i,hl,hu,hi⟩
      rwa [show a = i by omega]
  | succ h ih =>
    rw [foldN, Nat.testBit_or, Bool.or_eq_true, ih, ih, (bounds a h).1, (bounds a h).2]
    have hlo := Nat.mul_le_mul_left (2^h) (show 2*a ≤ 2*a+1 by omega)
    have hhi := Nat.mul_le_mul_left (2^h) (show 2*a+1 ≤ 2*a+1+1 by omega)
    constructor
    · rintro (⟨i,hl,hu,hi⟩|⟨i,hl,hu,hi⟩) <;> exact ⟨i,by omega,by omega,hi⟩
    · rintro ⟨i,hl,hu,hi⟩
      by_cases hm : i < 2^h*(2*a+1)
      · exact Or.inl ⟨i,hl,hm,hi⟩
      · exact Or.inr ⟨i,by omega,hu,hi⟩

theorem fold_member {α : Type} (op : α → α → α) (f : ℕ → α) (r : α → α → Prop)
    (refl : ∀ x, r x x) (left : ∀ x y z, r x y → r x (op y z))
    (right : ∀ x y z, r x z → r x (op y z))
    (h a i : ℕ) (hl : 2^h*a ≤ i) (hu : i < 2^h*(a+1)) :
    r (f i) (foldN op f h a) := by
  induction h generalizing a with
  | zero =>
    simp only [pow_zero,one_mul] at hl hu
    rw [foldN, show i = a by omega]
    exact refl _
  | succ h ih =>
    rw [(bounds a h).1] at hl
    rw [(bounds a h).2] at hu
    rw [foldN]
    by_cases hm : i < 2^h*(2*a+1)
    · exact left _ _ _ (ih _ hl hm)
    · exact right _ _ _ (ih _ (by omega) hu)

theorem fold_dvd (f : ℕ → ℕ) (h a i : ℕ) (hl : 2^h*a ≤ i) (hu : i < 2^h*(a+1)) :
    f i ∣ foldN (· * ·) f h a :=
  fold_member _ _ (· ∣ ·) dvd_refl (fun _ _ _ he => dvd_mul_of_dvd_left he _)
    (fun _ _ _ he => dvd_mul_of_dvd_right he _) _ _ _ hl hu

theorem block_dvd (d : ℕ) (hd : 2 ≤ d) (hu : d < 131072) : d ∣ block := by
  by_cases h : 65536 ≤ d
  · exact fold_dvd id 16 1 d h hu
  have hh := Nat.mod_lt 65536 (show 0 < d by omega)
  have hdv : d ∣ 65536 - 65536 % d + d := Nat.dvd_add (Nat.dvd_sub_mod _) (dvd_refl _)
  refine dvd_trans hdv (fold_dvd id 16 1 _ ?_ ?_)
  · change 65536 ≤ _
    omega
  · change _ < 131072
    omega

theorem bad_spec (v p : ℕ) (hp : p < span) (h : (bad v).testBit p = true) :
    ¬ Nat.Prime (target-p) := by
  obtain ⟨i,_,_,hi⟩ := (fold_or _ _ _ _).mp h
  have hu : divisor v i ≤ 131073 := Nat.add_le_add_right Nat.and_le_right _
  apply not_prime_sub_of_testBit_shiftCompRow (d := divisor v i) (B := span) _ _ hi
  · unfold divisor
    omega
  · unfold span at hp
    unfold target
    omega

theorem cover_spec (v p : ℕ) : (cover v).testBit p = true ↔
    ∃ i, i < size ∧ entry v i = p := by
  rw [cover,fold_or]
  constructor
  · rintro ⟨i,_,_,hi⟩
    split at hi
    next h => exact ⟨i,h,by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using hi⟩
    next => simp at hi
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,by simp,by unfold size at hi; change i < 2048; omega,
      by simp [hi,Nat.shiftLeft_eq]⟩

theorem prod_spec (v w : ℕ) (hc : (block * w) % product v = 1) (i : ℕ) (hi : i < size) :
    Nat.Prime (target-entry v i) := by
  have hd : target-entry v i ∣ product v := by
    unfold product
    have he := fold_dvd (fun j => if j < size then target - entry v j else 1)
      11 0 i (by simp) (by change i < 2048; unfold size at hi; omega)
    simpa only [hi, ↓reduceIte] using he
  have hu : entry v i ≤ 524287 := Nat.and_le_right
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by unfold target; omega,?_⟩
  intro d h2 hs hdv
  have htt : Nat.sqrt (target-entry v i) < 131072 := Nat.sqrt_lt.mpr (by unfold target; omega)
  have hh := block_dvd d h2 (by omega)
  have h1 := (Nat.dvd_mod_iff (dvd_trans hdv hd)).mpr (dvd_mul_of_dvd_left hh w)
  rw [hc,Nat.dvd_one] at h1
  omega

theorem sorted_spec (v : ℕ) (hs : increasing v = true) (i j : ℕ) (hij : i < j)
    (hj : j < size) : entry v i < entry v j := by
  have step (a : ℕ) (ha : a+1 < size) : entry v a < entry v (a+1) := by
    have hh := fold_member (· && ·)
      (fun k => if k+1 < size then Nat.blt (entry v k) (entry v (k+1)) else true)
      (fun x y => y = true → x = true) (fun _ he => he)
      (fun _ _ _ h h' => h (Bool.and_eq_true _ _ ▸ h' : _ ∧ _).1)
      (fun _ _ _ h h' => h (Bool.and_eq_true _ _ ▸ h' : _ ∧ _).2)
      11 0 a (by simp) (by change a < 2048; unfold size at ha; omega) hs
    simpa [ha,Nat.blt_eq] using hh
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j
      exact step i hj
    · exact lt_trans (ih (by omega) (by omega)) (step j hj)

open Finset

def chosen := (primes target).filter (fun p => rk (primes target) p < 32768 ∧ target-p ∈ primes target)

theorem chosen_spec (p : ℕ) :
    p ∈ chosen ↔ prs.testBit p = true ∧ (target-p).Prime := by
  have hn : span ≤ target := by unfold span target; omega
  rw [chosen, mem_filter, prs_spec]
  constructor
  · rintro ⟨hp,hr,hh⟩
    exact ⟨⟨(prefix_rank hn hp).mp hr,(mem_primes.mp hp).2⟩,(mem_primes.mp hh).2.2⟩
  · rintro ⟨⟨hl,hp⟩,hh⟩
    have hq : p ∈ primes target := mem_primes.mpr ⟨by omega,hp⟩
    have := hp.1
    unfold span at hl
    exact ⟨hq,(prefix_rank hn hq).mpr hl,mem_primes.mpr ⟨by unfold target; omega,
      by unfold target; omega,hh⟩⟩

theorem chosen_eq (v z w : ℕ) (hc : (prs ^^^ (prs &&& bad z)) = cover v)
    (hd : (block * w) % product v = 1) :
    chosen = (range size).image (entry v) := by
  ext p
  have he : (prs.testBit p = true ∧ (bad z).testBit p = false) ↔ (cover v).testBit p = true := by
    rw [← hc, Nat.testBit_xor, Nat.testBit_and]
    cases prs.testBit p <;> cases (bad z).testBit p <;> simp
  rw [chosen_spec, mem_image]
  simp only [mem_range, ← cover_spec, ← he]
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨hp,Bool.eq_false_iff.mpr (fun h => bad_spec z p ((prs_spec p).mp hp).1 h hq)⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := (cover_spec v p).mp (he.mp h)
    exact ⟨h.1,prod_spec v w hd i hi⟩

theorem entry_inj {v : ℕ} (hs : increasing v = true) {s : Finset ℕ} (h : s ⊆ range size) :
    Set.InjOn (entry v) ↑s := by
  intro i hi j hj he
  have hi' := mem_range.mp (h hi)
  have hj' := mem_range.mp (h hj)
  rcases lt_trichotomy i j with hl|heq|hg
  · exact False.elim ((ne_of_lt (sorted_spec v hs _ _ hl hj')) he)
  · exact heq
  · exact False.elim ((ne_of_lt (sorted_spec v hs _ _ hg hi')) he.symm)

theorem chosen_card {v : ℕ} (hs : increasing v = true)
    (hc : chosen = (range size).image (entry v)) : chosen.card = size := by
  rw [hc,card_image_of_injOn (entry_inj hs (by exact fun _ h => h)),card_range]

theorem rank_entry {v : ℕ} (hs : increasing v = true)
    (hc : chosen = (range size).image (entry v)) {p : ℕ} (hp : p ∈ chosen) :
    entry v (rk chosen p) = p := by
  rw [hc] at hp ⊢
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have hi' := mem_range.mp hi
  have ht : (range size).filter (fun j => entry v j < entry v i) = range i := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj,hl⟩
      by_contra! h
      rcases h.eq_or_lt with he|hh
      · subst j
        exact lt_irrefl _ hl
      · exact (not_lt.mpr (sorted_spec v hs i j hh hj).le) hl
    · exact fun hj => ⟨by omega,sorted_spec v hs _ _ hj hi'⟩
  have hin : range i ⊆ range size := fun j hj => mem_range.mpr (lt_trans (mem_range.mp hj) hi')
  rw [rk,filter_image,ht,card_image_of_injOn (entry_inj hs hin),card_range]

def swapBits (b x : ℕ) : ℕ :=
  if (b &&& (3 <<< x)) = (2 <<< x) then b ^^^ (3 <<< x) else b

def state (u i : ℕ) := (u >>> (17*i)) &&& 131071
def stepsOK (v u : ℕ) :=
  foldN (· && ·) (fun i => if i < 909 then
    Nat.beq (state u (i+1)) (swapBits (state u i) ((entry v (414+i)/2) % 16))
    else true) 10 0

theorem mask3 (x i : ℕ) : (3 <<< x : ℕ).testBit i = true ↔ i = x ∨ i = x+1 := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    show (3 : ℕ) = 2^2-1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem mask2 (x i : ℕ) : (2 <<< x : ℕ).testBit i = true ↔ i = x+1 := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    show (2 : ℕ) = 2^1 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
  omega

theorem toggle (b x : ℕ) :
    (b &&& (3 <<< x)) = (2 <<< x) ↔ b.testBit x = false ∧ b.testBit (x+1) = true := by
  constructor
  · intro he
    have h (i : ℕ) : (b.testBit i = true ∧ (i = x ∨ i = x+1)) ↔ i = x+1 := by
      rw [← mask3, ← Bool.and_eq_true, ← Nat.testBit_and, he, mask2]
    exact ⟨Bool.eq_false_iff.mpr (fun ht => by have := (h x).mp ⟨ht,Or.inl rfl⟩; omega),
      ((h _).mpr rfl).1⟩
  · rintro ⟨h0,h1⟩
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, mask3, mask2]
    constructor
    · rintro ⟨h,h'|h'⟩
      · subst i
        simp [h0] at h
      · exact h'
    · rintro rfl
      exact ⟨h1,Or.inr rfl⟩

theorem swap_spec (b x y : ℕ) :
    (swapBits b x).testBit y = true ↔
      if y = x then (b.testBit x = true ∨ b.testBit (x+1) = true)
      else if y = x+1 then (b.testBit x = true ∧ b.testBit (x+1) = true)
      else b.testBit y = true := by
  unfold swapBits
  simp only [toggle]
  by_cases h : y = x
  · subst y
    have hb := (mask3 x x).mpr (Or.inl rfl)
    cases hx : b.testBit x <;> cases hh : b.testBit (x+1) <;> simp [hb,Nat.testBit_xor] <;> assumption
  by_cases he : y = x+1
  · subst y
    have hb := (mask3 x (x+1)).mpr (Or.inr rfl)
    cases hx : b.testBit x <;> cases hh : b.testBit (x+1) <;> simp [hb,Nat.testBit_xor] <;> assumption
  · have hb : (3 <<< x : ℕ).testBit y = false :=
      Bool.eq_false_iff.mpr (fun ht => ((mask3 x y).mp ht).elim h he)
    split <;> simp [Nat.testBit_xor,hb]

theorem stepOK {v u : ℕ} (ht : stepsOK v u = true) {i : ℕ} (hi : i < 909) :
    state u (i+1) = swapBits (state u i) ((entry v (414+i)/2) % 16) := by
  have hh := fold_member (· && ·)
    (fun j => if j < 909 then Nat.beq (state u (j+1))
      (swapBits (state u j) ((entry v (414+j)/2) % 16)) else true)
    (fun x y => y = true → x = true) (fun _ he => he)
    (fun _ _ _ h h' => h (Bool.and_eq_true _ _ ▸ h' : _ ∧ _).1)
    (fun _ _ _ h h' => h (Bool.and_eq_true _ _ ▸ h' : _ ∧ _).2)
    10 0 i (by simp) (by change i < 1024; omega) ht
  rw [ite_eq_left hi] at hh
  exact Nat.eq_of_beq_eq_true hh

theorem fail (v u : ℕ) (hs : increasing v = true)
    (hc : chosen = (Finset.range size).image (entry v))
    (ht : stepsOK v u = true) (h0 : state u 0 = 126976) (hL : state u 909 = 47)
    (f : ℕ → ℕ → ℕ) (start : ∀ y ≤ 16, f 0 y = 16-y)
    (step : ∀ i < 909, ∃ p ∈ chosen, rk chosen p = (414+i) % 1819 ∧
      let x := (p/2) % 16
      ∀ y ≤ 16, f (i+1) y =
        if y=x then min (f i x) (f i (x+1)) else
        if y=x+1 then max (f i x) (f i (x+1)) else f i y)
    (finish : ∀ y ≤ 16, f 909 y = y) : False := by
  have sound (i : ℕ) (hi : i ≤ 909) : ∀ y ≤ 16, (state u i).testBit y = true ↔ f i y < 5 := by
    induction i with
    | zero =>
      intro y hy
      rw [start _ hy, h0, show (126976 : ℕ) = (2^5-1) <<< 12 by rfl,
        Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq, decide_eq_true_eq]
      omega
    | succ i ih =>
      obtain ⟨p,hp,hr,hh⟩ := step i (by omega)
      rw [Nat.mod_eq_of_lt (show 414+i < 1819 by omega)] at hr
      have he := rank_entry hs hc hp
      rw [hr] at he
      let x := (p/2) % 16
      have hx : x < 16 := Nat.mod_lt _ (by omega)
      specialize ih (by omega)
      intro y hy
      rw [stepOK ht (by omega),he,swap_spec,hh y hy]
      change (if y=x then _ else if y=x+1 then _ else _) ↔
        (if y=x then _ else if y=x+1 then _ else _) < 5
      rw [ih x (by omega),ih (x+1) (by omega),ih y hy]
      dsimp only [x]
      split_ifs <;> omega
  have hf := (sound 909 (by omega) 4 (by omega)).mpr (by rw [finish 4 (by omega)]; omega)
  rw [hL] at hf
  exact Bool.false_ne_true hf

def dataA : ℕ := 0x178fe6f17bde2ebbc457787bef0b8de0edbc103781d6efe6ddf79bbbc37740eee1eddbefbb76776aaeed43dd9bbbb2637632eec44dd751bad8f7557eea3add433ba73b74e46e9b0dd253ba1fb74216e815dd001b9bbf72ccee590dcaf1b95177290ee413dc803b8cfb7191ee2badc3fbb87a370bb6dfccdbd77b79ff6ec1edc99db8a9b71236dfa6dbd6db771b6c376d856da77db2fdb64336c6ced807dafb5b5c836b846d66cdac43b580f6a9bed519da9c7b52ab69956d141da23bb443b68036cfc4d9f3bb3b776714ece02d9b09b3373665f6cc94d986fb304f65dfecb74d9617b2b9f6567eca66d93a1b23836456ec7f0d8d7db1a836345ec673d8cabb18136300ec5b0d89e7b13936267ec4b1d8885b10cf62156c3e8d86b1b0c9761826c2c8d82c7b049360536c046d805daffcb5fc06bed5d7cd9af7bb5eee6bd28d7a27af3fb5e4debc86d7847aea8f5cf96b9d1d735bae4bf5c876b902d6adfad2cb5a24eb3fed67dfaceb759936b2b4d654bac81b58e6eb1bed61c7ac24b581f6af09d5dadab60f56b76ad59d5a95ab3035649eac75d574daad3355886aac5d53abaa5175496ea8f1d5063a9ec353d3ea729d4e17a984b52e86a5a9d4b3ba961752b3ea4c2d48c5a912b52166a2f1d4523a896f50ea6a19ed424da82434f5ce9e86d39d1a738b4db169a9fd3515a65e74c9be98b9d30a1a602f4bb069748d2cc3a581f4ab8e9541d29ffa53db4a31e9418d2711a4b17495fe9280d215fa42474827e8fe6d1f19a3b874746e8e06d1ae1a32db462568c17d16b5a29cf44b768956d1151a222b43d6687a9d0df1a18cb42b968329d064da0b6f40b6e805fd00ada00773fd167f7ecfb4f9f4d73e8167cc3cf9699f27f3e4867c6ccf8799ef133db567a5fcf4ad9e7db3c99e791bcf00f9de3f3b66676c3ced7b9d7eb3adf67597ceaa59d38f39c5672a9ce4c99c837387e670b4cdc899b8fb370ee6d81cdae59b4273627e6bc5cd5939a8e734ece68dacd0a799f63336266673ccc7b9984332fde6520cca179936f31d066394cc69398b0b3150e6295cc51998a0f3120e620bcc3e1986733068660b2cc07b9805b2fc065f08cbe059760b2e50e5c6ecb88f970532dd5e5b8acb6c1965c72cafe5782cae8d95ba72af6e5458ca6ad94ad32952e528dca1fd941a327f864fd5c9e259391b270fe4dd7c9b6d9360f264ce4c2ac97ad92d872574e4ae0c951f926d3244be480ac8ff191edb23c1e4771c8e5391c23232a644e6c88779107721c6e4375c83e59076b20c36406cc80c78fcc71f4963e6bc7b9f8f5bf1e8de3d12c79358f23b1e0b63be0c76dd8ed131d9ae3b2cc76298e81b1cd363802c6ff38dd9b1ae163583c69db8d2d31a52e3487c68a38d06f19fbe339dc66b18cbe318f563187c61ad8c0bb17bd62f5cc5e298b7d316f762de5c59df8b1c71629e2c41c57878aebb1578e2ac4c55778a96f14d862989c51818a2df144262764c4ce98986b130a625edc49dd892d7122de23f8c460588b6f11186220fc43e3883b310586206bc3fcf87e730f99e1f0cc3d8f8776b0ee8e1d8fc3b19874170e4b61bebc379586c670d4f61a47c3423865770c7761813c300985d430ae26152ec27e784f0f09c0e1345c261f84b37093ce11fbc23af8475308a6e1120c209d83f2b07cd60f67c1dc18394306b1e0cdcc179d82eb7055760a5dc146d8284b04efe09bec0fff81ccf035ae065bc0c0f8167b02a9e04ccc08d380e5f019ee02ddc054f8077b00956009dc010b7fcb2ff64dfe3cbfab77f54afe50dfc56bf8537ef32fdb1dfb12bf5cb7ea16fd235fa37bf1c37e34afc5d5f8b1bf1457e19afba65f662bec897d4c2fa7a5f4dcbe9a77d1b6fa085f40abe7d97cdbaf910df1fdbe3957c436f8345ee70bdb137b55af6a9dec8abd9037acc6f56ede9babd2af7a0aef35bde6aebcc2579826f301de5c7bcad57948af280de48cbc7cf78cc2f1745e249bc4817870af09dde123bc1b1782d2f0485e072bc0df778faeee7dddbdbbb5177576ee9fddd12bb8b176ec2edc35db47bb66576b02ed55dd9e2bb3777669aecbb5d961bafe775f32ebe1dd754bacc9758baeaeedd50bba83775032ea01dd34fba60f74906e8eddd13cba24f7407ee7c7dcf89b9f077393ae704dcd82b986572e12e599dcb00b953b72962e49ddc8dbb90d3720fee4095c7c4b8dbb71a4ae33edc65cb8c0b715b2e26fdc48eb883970fa6e173dc218b83f5707dee0c15c125b817f7005ee0045bff3b7f5d6fb1edf2adbd83b7ad16f0b6dd86dbaf2b73b76e516dc535b732b6ccd6d7d2dae0db5b2b6aff6d5b6da9a5b52bb69856ceaed975db261b63f76c22ad7e0daf0db5c836b8a6d6b7dad5ab5a976b28ed6445ac58b58a56affad5e5dab08b55ff6aabad5455aa12b51eb6a3b2d444da6d0b4d6569926d309da60db4b91696aad1f45a37fb467b68ab6d132da1deb439f681ced0325a049b3ecb67bfecf3ad9e00b3b1d675fece62d9cc2b386b66ef6cdaed9afab354166866cd09d99c8b32ad66542cc7e59899b2f7765a7acaf0d95c9b267d6493ac90dd91afb235364682c8aad9140b219d63ff2c7fb58ec1b1d65639dac73558e2eb1b8563656c6b158d17b18b562f1ec5b9d8afbb15c7628bec4f258885b100961ef2c3bed8759b0dff6190ac30f58579b09a9612fec22e58426b07d560f02c19cd82e5b0547607bec0e8d8177b01c360092bfb3d7f5bafe695fab6bf1ad7d7bafa9d5f22ebe0557bd7af76d5edbabd8d57aa2af3e95e48abc705788faf0655df0ebb9e57733aedd15d6f2baa9d749fae9215d1d6ba335743fae7835cd1ab976571fcae3275c4b6b868570bbae11d5bfcab7e2d6fbcade6b5b9e2b6e256cfbad6a35ace6b4e156905ad1875a062b403567e8ace6f59c7eb2dbd6512ac9fb58fb2b1c6562c3ac4fd587f6b0efd61a3ac23f58136b02255ff9abebb57a0aaf2dd5d7dabab957302ae58d5c6cab71d56dc2adb6d5b25ab61b56b6aad29d59aeab30356552aca5d5897ab11155f52abc955780aae1155b3eab4cd5690aac9d55832aac2d5513aa991551a2a9d8d530faa577540f2a7a654e50a9c9b537b6a6c254d7ea9ac153522a68ad4c9da98ff5305aa5ed54bd1a977352b6ea4f454970a92c352466a462d47f3a8fb751e06a3aa545e6a8b5551596a2a854442a882b50d6ea197542b6a850d5085ea0cb5407ca80e74ff529fc953f74a7c9d4f8929f0953ddfa7b8f4f3e29dded3b90a76df4ea469d05539cea73974e7169cdfd3962a72b94e3929c5453890a71094e1769c0dd380ca6fe94df729be3d373aa6df74d9969abad353ca692f4d10e99d9d3398a66f54cb32992a531a6a62c94c3ee97ccd2f75a5bdf4b66e968a52c90a58f14af7295e9d2bcda50e749dd2939c52615a4c1f4930a9238d241da482f48fe691bdd2336a452f4888a9105521cea418d482728fe0d1f9aa3edb47d028f3ed1e4aa3c6b4761e8e99d1d18a399b4710e8e03d1b3ea356f4693a8ce0d1973a317f4612a8bec5173ca2e7345a228b0b515b3a2b134543a8a78514e4a298d452de8a31d13dca27a744aaa8950d1298a24e94473e88a8d1148a21a143e1a876950e60a1ca34389e866d50c62a170342c628541509cea13854237a8449d0824a101941f1283d350785a0db54175682da50569a0ac74107e819c50284a04d94066a8037500239fe8b3fc9e7f924ff099fdb33fa767f39cfe0a9fb6d3f67a7e76cfc849f8253ef7e7deb4fae09f4dd3e9967d1c4fa1a9f13b3e1aa7bfc4f7c59ee233da7e7b1fcf6039ebe93d6fa7ab24f4929e8653d02e79e4cf3b19e6d93cb667960cf27c9e4db3c76a787b4f0ae9dff53bd0e7744cee629dc6b3b7e676baceca99d7eb3ab027543cea789d4a33a87a74dace97f9cf9939e9673a74e6919cd1139632729c4e5059c8613908671fbce3169c5df38a1a71224e21d9c279383de6ff64dfbc9be8f379d66f10cdd289b92b36fb66def4da3a9b30d363fe6c70cd80f9af9b35ebe6baf4d7559ae5135a626b41cd6149ab09351c269c04d3509a66b349fa6913cd11f9a1f13419667b34ceb299c81336e666c34cd7799a47333f266694cc489981932dda658b4cb07993ff326f664cfcc95d991d7320f66418cc8289903331b9e63274c63f98b653150e62404c4779875730bde610fcc1d498271303326040cc00997ffb2fcae5f7f4bd6697aa32f4025e6fcbbef977d32ed665d7ccba7b974d32e6fa5cc5cb9229714f2e2865c194b7fc96c0f2d7e25ad24b54496a772d4d65a4fcb436968132cf6659a64b2fb965c72ca2659404b274964a72c3ae58684b0c1961472c21658324b01995fa32bcb2576c4aeab95d1b2b9e256f44ad7995ae12b4ae5659cac0e958052af3255bc4ab2d955b92aa2255234a902951ed2a2665428ca80694ecf29d4a534dca60894bb7296725293ca4d39497d2920a523cca3ce9477928e6251ae4a2f9945032882650f5ca194942b1284c64fa449e8593c99278364ef7c9cb79392d270fe4db6c9ae693483265ee4c77498d09313b262524c33c97d792f5b25c8e4b4b4966f92b23254a24a26c9435927c924f3e49d8c93999272124dee49a2c92fa9239d2451e486c4906f91fd123dfe47bb48f4c91e8723c96474348e5391be72374a4654c8c97918db2319245a848b2f9162922a4e44e54898b912cf21d1643924865b90c33216c2429c4844e907fb20efa41d94833a9065120b9a4150c82299040b207b6403848052900031ff523fd6c7f268fc611f7d23ef8c7d738f9a91f2da3e35c7c658f7b11ecce3d45c7a6d8f3af1e5de3c87478c98f0d31df8a3becc77648ee211dbe23b79476dd8ed071d7023ad8c755d8ea191d3063a3b4746d8e8331cf9a39ba4734a8e6831cc523964c72758e42b1c67638bcc713a8df991be6637a5c6f2d8ddf51ba46373e46e4f8dc7b1b7ee36fac6dc88db311b64a3667c6be88d60f1aa3e350bc69bd8d2fd1a5e23475c68ac8d12f1a1fe33e74676b8ce8f199ca3324465dc8cb53196523277c64ce8c88f190a631fe463ba8c65518bde3169c61e38c385184ee3084460f08c0d917f122fdac5faf8bef917db62fa345c498b7d316f822de445b178b58716a5a2d03459cd8b0e9160a62bf5457cc8af0915d162b98456738ab19154b22a91c551a8a8fd1506e2a0ac53df8a75914e9a29b5452958a44d1470e28dec51218a0bd14156282644ff589fc713f5e27dcc4fb089f4313d1e2782c4e5789c67134ea264f44b87896c112d52256244a708947b124fa245ec489989073120622394446ef88d9111a6e232b4464788bff116ae22b34456088a49113de221ec42f08854b1079620ee44122880d7100161ffb43fe487f390f7d61ef4c3dd787a110f39e1e34c3c3c8786d0ef4e1dc143b19874b90e7e61ce7c39c0872550e20a1c1d437dd86f0d0ddf61b85c364b86c730d8ce1afbc35c486a870d3ca1a74c3486869010d02219cfc335a866070cc021978c32b8864f90c9921909c320a862830c10a181cc2f9d85deb0baaa1696c2d098594d0ad5a15a6c2b2f856170ab6e1558c2a30854550a68214a04290a851070a1de1420c283b84e6709bf613654269484c930966212c7c24b484903090621201c23c48477d08e5e11c14236a845f708a621105c21fc843e70871a109cc2121841cb0810e0f9941ee783d7b0798e0f2141cc5838e3070820d9b41aee8358f068ae0cc94198383259063b60c67c18488308505d6e0b6a4162c82c23056960a78c138c826f504d5a098d412d88259f0477e08e5410f8821c10436a085cc10a48210d041f607dec0f8781efd03cda078f40eca81cc90391a070b40dec81a4d0322a0631c0be5817bf02e46058e40b19815bb02ace054dc0a92814a1028b2050ec09ab813450246e048ac08858103f0201e03d3c078680ed10171202af4054080a63013ee027ac04a7809430120e0220c0438807c900f1a01d5c03a2806cd00d7601a8c03068059500a2e012f40240804630084e0106c01b9803550065600bbc014180259004160066400ba8010f001e200124000f80013
def dataD : ℕ := 0x57fe6bb375d61ae9ad7446b8235bedad9fd6a3eb3c357b5aba6d5bceaa7b52a3a8c5d3dfe9dc74d83a6a9d2de695cf4abfa4f3d245691e3480da247d0d6e85b3425fa112cffae7e7b3e999effcf51674d339679c95ce44e70f737e19be0cdd466dc736bb9a5ecc52e617f309797dfcbe3e5df32ef396f4cb53e57572b979556ca606520b27b993acc9c7e4b3b249591a2c8bde45cb22a990c8c8166402b1fcf8fb0c7cae3cb71d4b8e66c6cd633d719098c53c5f3e2f5716f98b79c5a8e2d2715cd8a74c50ce283b12e9895ac4abe24fb10c78848c3cf61d1b0e7d8714c32d617e70ab7853cc28060ec70745836bc19ae0c6f061d82b4c0e3e06d70337817dc084602ff01217fd3bfd8dfe96fe617f2ebf7c5faf2fd2f7e85bef0df71afb2d7d54be7edf1eef7bb7bc2bd9f5eb16f54f7a8abd25de8a6f449790cbc5e5e03aeedf7750bb4fdd9caec6775d7bad65d60eeac97555ba905d2cee90d743bba125cfdee7dd73e1b9da5cdc2e693730db960dc8d6e373717eb8ae5c55ae1e37046b806dbdfede956f13b7615b89edc476db8b69bdb406d9d16c5eb60b5af9ed6eb6b60b5ab5ac56d6016a9ab54bda63ed1156880b40eda03ecf6367a9b3ce59de6cea56722b375d9a5ecc576614b2f9d97a6cb5765a8b2ccd962acaeb6539b2775937ac91d6476b224d8ff6c773636db1b258cc6c59f629fb13d58972c41d6188b09ed8492c1cb60bbb050d8226c0b3603db00457eb6beb55e5aaf00577b2bb4d5da0ae88d726eb9195c12ade9d6e66b6315adcad5b5697eb43359c2accf5664ab23d5864ac0655f3aae29562faafcd57aaab0b5561aa9a55496aa45551baa7a5537ea9af54c2aa29d5052a7a9532da98054bb6a5a152c4a94cd4982a4ab5158a8a4d450ea2695117a87e54386a13f5084a83c541aea037500fa7fcd3e729ef34f22a7705397e9c7d4deda6a25342299934c70a631d314a97a34b76a5735272a92f14934a49552372917948a7a430d209a902347cba3e051e868e7346eea36cd1b328cc34628a2fd517be8ac94562a2ac5149a89fd44e0a25fd111e879f43c1a1dbd0e8a871d435aa1a950d4686974285a123d081e83fd41f2a0ebd064e82f74159a0abd048e82134102a06e5035a815d40aba02ad011680754022a006cfebe7f413f779f584faae7d433e759f0d4f7327b4d3d9c9e98cf4927a0d3cc79e4dcf10278773c199e0a4f00a772b3b779db64ec56761f3afc9d75ceb3e75873a9c9d414e9b674993a439cf1ce73a730b39799cb24e382718138989c47ce1d670cd38129bfecdfe66fef37de9be34df026f77378e9bc54dd226e3136df9b6d4db5e6d9736c89b5e4da466cfb36389b164d70a6b25353c9a99cd49269a134939a354d13a688534379a01ccf96678333a199c5cce0266f3336799a1ccbc265ab32bd99544c9ea6483322d9911cc84a640131ff98fb4c6ea634d318a98bf4c5aa62253103985b4c2b26137309598444c0ee5fcd2fcb97dd4bce25e472f1b97754bb425cf72e759721cb88a5c312e0496f1cb6925b3b2d9196c5cb61a5ab92d3e9692cb3ce59b12cad96524b20258f72c6e962fcb0e258532bd3955b4aa3254dd2a47951bca87253f329f894e34a686533f297e94ba4a58e529b292194864a42e520728fa94694a21650ed284094144a0324ffb27eb93e9c9d9e4ecb2744939dc9cba4e3b26c9936049aae4d27267793154980a4bd72585928fc93a2497124b0924ec913e489524349215c900a47c123d191e148e9246d1236691b1c8cfa46772321918ec8c6e462322e2915f48aa244d52263912ac88da4463220a91024880e43a721d190e2c861a42e1216190a6c845a42272101907b48376413d20998fb947d823ebd1f428f80c7b663d6d1e9e8f45c79b63c831e288f05477563b9d1dab8ec8475a63a6b1d308e7e4735a398f1cbb8e31c70da38491c0f8dfd46fde37a71bd08dc646dce36cb1b5c8daac6cd636351b198d76c6b32357f1aba8d5b46a9e352b1a8d8d2b46912347f1a1a8d04467fe33ef19cf8cccc660a32e719558ca5c64d2325b190a8c74c631e314918a18c47c61da30e3183d8c15c60a62feb17ec8bea45ef62f5517a18bb945da22ecb17608ba8c5d422e3d17188b88c5c3a2e1716ee8b61c5ade2d4716738b36459622cab164e8b244590a2c2d16108b01c57962ba715a98ad2456622ab915408a9a4549a2a2d15088a704534a298d14c28a514527a2901146c8a35c51a628bf145d8a1fc50b6285913f689f3c4f7e26ed136989b1c4d56269d1328899244c1225df12e68972c4b76259d12ca896444b16252f126a8932449662499123d89104484e241511ed88f4c477a238111b488d5c469e2331119388c2445ea22e3116f88aec453a227d113988924446e2223110f8886443e621d510d88865442e22157109f884cc421620fd10768830c418220b710578821c40f6204f100c87ff43fd21fa30fcb87dcc3e9e1f0d0f7f87bec3dda1ec50f6187a7c3d261e870f14878543c121e050eea8765c3b0e1d850eb9875443a321cf10e6f8731c39461c970e3f871c438861c310e158705c38221c070deb86e9437361b710db186d34368a1b3f0d9a86c8c36421b030d6a86b1c356e1aa90d5286a44350e1a7b0d1e86884343e1a0f0d018680433f619b30cd486684332a197f0ca78651c328619310c8c86374319e18c50c5b862c4315618990c3d861bc30a618410c0d860142ffa17f30bf885f242f8e17990bc585de42eea175b0b9f85c342e0e16f70b7585b7c2d8216b30b5685a542d22166d0b338588c2c1a16050afa857542b9615b90ad9856542af615650ab1855742a82153f0a9d8548c2a3a15150a878534c299214b50a4e8525c28e6146f0a368512c288614390a0f8506427fa13f109f584f7427ae13ad09c884e3c26f2136b09aa84d3426821335099284c1425ba12cf095f84af4256612b1093d849c424ba123509178489c2436120b08fc8479423aa11cf08e1846a4234a11a308cf8459c228a114308898442421e210ef085c84284211e10850841841e420ee1071081e840ec206e100d080083fe41fda0fe707e883ecc1f560f9f07be83da41eca0f4d07a083cbc1e460f0b078483bdc1dda0eeb076783b041d6e0eb5075783a641d260e8d0742839cc1cde0e5b072b839541c920e3907198387c1c0e0dfb06ec8374c1b8e0dbb06d4836841b120d8506c18359c1a7a0d3b06948347c1a220d0d067c833bc19c20cc5065c832dc19660c9b06498323c190e0c81063a831c418d60c3f0617830b418460c0f060482fe417e60bdf05e682f24176e0b9905cb82e4416f20b5b05aa82d3c168a0b3d059582c9c16420b19058782bc415de0ae5057182b3415760a9d054b82a5415220a89053e829cc14da0a6505308297c14aa0a47051d8287c143a0a1104fd827d413e609e904f08275c138a09ab04d3826841332098d04c38260c12d2095304a68252c128e09410499824b41252091b04828240c11ee08f304738237c11b608d90464822f4117608ab044c8219c10ba085b042b8213c107e083d041282084103e081304068200c0fea07e903ef81f640fa207cb03e381f040f7207b303ce81e2c0f12077103b581d7c0ea6074f03a481d0c0e6a0725038e81c440e0e06fb037c81bd40dde06dd036b81b440d9606c3035c81adc0d5606a1034f81a6c0d060681033e819dc0cc606590329819440c960645031f818ec0c52061d030a8182c0c0a05f902f8817940bb205d302e7817340b9205c702de816c40b5605a902d2816740b2e059302c8816340aea056302ad815540a9e05270292814640a2a05130287814240a0e0501027e813ec09d204df026981334099604c5025f812ec095e04a1024d812440912047f023e8119c08c2045b022981134088e04430220810f408560425021181064082e040d02038101407f603f901f980fbc07c603dd01ea80f3c078a03b701d580e9c073e039501c480dd406e2036f01b580d7406b2035701a980d1406760339019a80ccc06520327018880c0c05fe02f7017980bb405ca02e1016d80b54059a02c3015d80ac4055202a3014f80a4c0522028b014280a0404fe027501348099c04c6025d012b80954049e0249011f808e4046e0231011580884043602090103807ec03ea01f100f48079403ba01d100e68072c038e01bf00dc806bc035a01a300d08065c031e018b00c1805f402f2017300b68059402be015b00ac8053c0292013b009b804d402620123008c8045c0226010d00858041401fe00f90077803b401ce00e300708037401a200c50061802fc017a00b30058802ac014a00a1004d802540126008900438020400fa006f0035801a400ca0063002f8015c00a2004d0023801140082003b001c800cc005a002900138008c003a001b000a80044001e000b00048001400060001
def invF : ℕ := 0x92095efe356c3efc259ec47893bfb58485e27acaa0fe04c0da44a04a2c6f987ac7bd30e762b6d56d29cc8de71bce15fdcd61bb949b7463dfbb9593ef5c2a149cf3378b1b7cfb49f02d1cb28d0678319000ea09bea143965dc8f5744fe79bf0b8912168c52f18ed0dca3d5752b8ffb4a0f2f70c9bec51245f09cf6113cba5d0773a3d7e37ecf2dd46e9fbc69ecca3952e45600373ac068e1a90c53cfc9a3b663c9ac1b96f5ab07c609dc2dd830c59d494e2ad09b47587a992e18249fb86523c97ab8d2fb1b3a961af576994d0758f6e367fd2731e6be8d46030a8237c81996dbacbfbfda1175c2868b2e25c66874bf28504f3fcc478c5665c8c37e85b89d1ba0975d398a3a914ad700930686183aaadbde90d4fa8ae0a3ba7ac467392ec59839821885cb08501b4ede3385a7a6f8ed2f9994d0388d9d4ac951c17a1253e66369cb0d5d1cfccdf19775f4e03f0cea8859983a097472c92c6308564f0fc7bbc0bb89b302d241595c93886b681dd4fe740bfede3ac2d4dc6b2e575a01a7ec98daaa4c1c72d4d47400cb62328136b31441a09ef0537e2a491c58a05d312684f5a0851fe8ea62da76b01006b2228311c53a13ca235966a51c48d0754808ad1bd0f23c95e07ba2df3f3b752b59d5662405de49b498a5832b960dcf07cfc938bd6680b0ddc12ddd9819087abefa1d30ca302172eb582c638e3addcc8364f792146cf03974ba9f0dd16a220e5f399d39b27eb091bf123a85220cdaa8e3da57219643efbd383d1902b015475c7988f61e8375a90db1c41fe44282ec99220b0eea2d836b782b94a3810b4ccbc51b92a3a18b4fe98387be177c343edc20ec07e08d7ecf7905e10a05af5ff054bee04e89c1737b1bc44459dced22eb321d8d47c5cd35fabce545d50296f25ce59f9e0311129038f4bbd11ce77c211fa0d1664acc109ca4daa13d525b85661cb822ad957fb89a77c4ccef45edc84a1761b8b7dbd970bfa1f8002325c6fd5cf339438354a4c88f837302a004d451892075b8964e32e4dfb98fb2c67d1961b9a4a5b632e99e646a9144332827a40dbcbe28ce86b6e131becc2a9088fd0105bbbede190132d28f4e5420a55207d04f2ed2e3c66cd9aed933776fa4646f7cb566ed949784f1b4473cd4fe3a657b71ca9f996618497d860640bec53181bcd5cb285f244db90448c8bb9ddd38ba06697542a38945678992b737aa6e49b37ee284581270e62aa5f5b9423b85311f085dd29ec0cbc7b0c4746b9eeaab623d9c82d14496208f4a42a237d25fd7e21c8dc58ef5e14b5d72f76993c7fef5d991e63f04801de70f6c36c03ecf90d42a55b82233990dd8b11ce51ec407018dba9e93545af4406e831dd00f21fafe0e689a2f2dbef003badc07df9e2cdbecd3f753dcf7a4d3267cd39cbd4d693b0c0adbfeb90cd0ee87630fd2b6e9936b22100a470993be3ffe5731ced387db86e2067f894a19173f0a5fdc528672a8cedfaf289bb6331dd8fb8317b45a6941ed62a1efa443ac8064ee8592aba143cb8543a02d4315ab2c705ae3de50c0f71537e8a18ad99b77f74c666e7a3229cebdc89da1df2fd68fd94982da733b518e9a1fc7cb3e03ba9e495352087214b8f72f26e51a0189685919253807a0918c6dcd7ac0d91c64fdfc54ac7ce8b16a14a238000faf0d1ce1bf86f26363267e846197224f797403678f60ef55e1423459f2ca3536b78de5ce1798dc926aea4b11a3a16d7042eccd57c9b00685398216f1d61640b08fd55081d23367e30c5cab234804c815a14459105bd6ee76322e81224300eb6987d5dbd5201a7340f69d8d40bde1f179277322d37d6d5a1d842915601435f293f96cb12dbb5c29c7a8c814444a47695894462007aeaaebb7a8044f0e7474ccafd2979f17cf642220bac1c29e14108caf239222ba06bc123b3751b3e67198ea45584dbe8f80c87de4f38acc98d1db92221ab2cad1f973ea863435e62f5b5cea8e1968dc45aa71bb70b968e33000b5c411ae483eb3038d48721de4b1bebaa50979281a777f9b10c337411be0653920ff45c1a9a40e98eae0ebee3bcbd07e52ab4e24c99466f6e0b76c7adf79bc3de509e0d898bcb8a2e96a279a52823b63aab73b47b4ac62d967b5adac852a42b10c28f496b4925b70cfb0104cabdc618b3a87e08d164dad2d71f248860b65e6a4768480ff97724e22b10a18fb79cb5ac96251289c2f68f53582506dcaabcf6736a100296c879ae52893d9853903b7de98bc6dc6b83e483856358eb509e770e7150ce94be4311cc531768b709f693a5f46eccd9a8a67eb183fcdefaf4a52aad894e3de94260a7875e6a3758eda6d3aa077334d0a0eab655c81a68e78605f37b5914eaf85c0c916d441e800039f8f9ff917d8eefa65614b21c5475decd4bf94e6d143dedf9e7c1b4e9a427473e638ec9b38c1f4be55a66152a9363b7718bb118b1e1d4c6cbddbdc9590801c311cbb7393c3749ffd7a2b3a951e0d6da712559d6c1641f4a7eba4da3801213cf032f691c0b61b3970b5242c856239a4dc3916287330221fa9f555cfd9dcf0a34d4f1a4051e127fe1ba2757213c434595bc1820ffb8099889ac31456c058d530f17632c1168e549051f3cd0780d58c7bd7255a1aa0e57c1700f068a0c2c61cf105c4ede891c61f480390f87a9d15c450a7e1f0fbfe35d5a0793effbcd865071f3c7d14318880c32500911cd4758bc46298e1f592742de434b123752d1bd135670c57628c5f90cd6c9067acbfacceb4558afa1dedac0fb04ffdff9a22a398c833a75974a916b425407e88710288f5ae4748e635476ad7fc555a8a587410ba456a92d25d6452458220268353f071bd6f96badc5eccc6708923541c73e703e88810f1502240b367f6fc6a6a2ddb24c9f95bb832e4e8b1715614385bdf9dece69f09a178ac6785ca8855c3a0ccbed4293d315a5e137e0a70245b10a83806d75eb57c4615478ab959435fc11663dd9a49ccb0333c9eeb3c04aa59b69053301c3f0af7c29a778bb604f2376abb2655623e65bd592fdfebde8b3fe53bb2492a41261800a12f6b4c27e82be630bf0b2a12533e735f4d69ba8d586adde928779bc772daa6f73aa1c7a2e40b1bda02b7c56d5fb2d80ebf39fb14004222ee720d0d3fcc4bb8d316fe10d05e141b62155a0b6d3e64422806365773bb73f0b7b1a817c4e28ad8e34df3147c99c9c63ab8de652025a8c9dbcd9a52461a052e8ed3cc7600b118f9454b3c0cac07f8338744c27900dfeed8fd35b901711b6fe303014622d5679cf471097616b58950ec807918302ef639bf36909a3dfe1908e42a980373e881b073a5a8f9c2c5a81ab7454578945143ac01067c4d581285d377253c6f3b3ac63aa683d8a50583f243d01cb980a37e768b402fa9b26e22246e945a208bbe42ec2c554ecc04af54975b742d2dc1ca3b2f31f2883c386b4e944166ac0045cde54160686d1b4a548324057d65d21b8ea554ddefef37356ccaca8b1a173ddc896634d12d89c8ce1367e7afa152c0fdb2a7885460289a3a1063bac939f4cfd6987ab5ab38742e2c194b9b95bf8cca70d567d6f25defdcd3b461fbd0d5c9b68c823b6a2d22b53ec39e783cfd74173e3f7fb1f77913ed3d0429b536582fb364a306f8f07ac06c4a593316264765197edc0ec5ab23b747797d34d531abca684675280f7d740ff7f34cf0149a66251e7da8505ac2bfe88c0039138a17ed1b50fb375d161dc23d4a8755613995a3a61c8172f26350cf6bca6162ca21d97d24729cf6384d56c83c4c3952e25f87f7d1d132239729d01d1593e721fdfca593ef0cc9ecd389749f4e1bc73ee261063c1ae4ecbef5812f7d6bd86131984968b55af1858d9764a937acccfd1e61c63576ae4897b3194357f64429a41fabf2c68f97131c355880b1aff218c8f141f79e0bdd3ec3037fe6d97e454432865e2bf77f73c79f673f2811d6630e034cd3b0627c62632c30d4cb202b998be9e88bbdbc4e07420b34cbf39d0f784c2799a2ddf5f2bda87bb6660bd6d7f12895ddbd4231b87c0f55d4ccb7fdbab86752eedd5a781489aa9c1f52a100142332d258869a085c91d9e1fa3fb4ea106940f6cc5ab61ba6f4f53bc337f4b2aed6a795b31704892f7b7695267b13655174d15017d394ac42248efeee44e4a01c35ba0759ac8fb31731251f59e65ece511ce61b5afc8fe2ae12f5901fa7e3e90e01bee31313481e13ef980425689e254a2d903fc06454bd95dac5c8093328d79183d8b8d5047a8f3f8e7d47ce6e38d1e82d968c4316590a36fce100d6212e0fd2edd2099c6cb43986c157c44ce157cce94fcbed6bb53214aa2f66ccb638ad0fdfd3c2c0d7d9b3fc42ea7de8072c393d8c2a30f2a57c91cf8318adc4e0e5361df0bd6df176fb1682c68757cfb02472bd7b2c527eba44b8fa43b1f8b18dcc5039feeb2aa207a3b068212e14715bc72ef562c35ffaf76df2a6b996daf7f70cb6561d1844b8e18c79f5e59349b942f9e48abdcbe207f6e0fc014761abaa0ac85d2ff17a56129f04d9be2067fa148f0fdaaf2cf31a8202fed8292ca469977cf8feb35a427d4e73c915bbc46dba6ad2e1642320099fffd7925e3862b15cf169c0b64341571d9848002b8f2a3ea41a5e6d93ec07abb96f5adf96571447cc26173d0ecaf611f6de7d18eebe0388d5f6209006426339f323dac9659535e75b50eb4ed7fa329ebcc588138ba94c06636da9ddca1daf17bd7b114ecb0bf6fd1697171be875eae4fe5919d81d0c3ba199f52f44a492ce32342d0935f73dca0643eaf1e33caacbeda8eba2ca511c283c98fc97f029113b65fb5074d8fb1e441b347d440242e6be819e4f52be665d04117dc86e2f363398f478c2d032fb307e16a0e90ccbee48e789cce743966cea2bce56a1852bb22ccf7f61e8e59caeef675a217527455743aac27c4e97f90d9fb556859d731aa19c41a41216f6fce5e4139721e6be11cf355c46cc2da568182c08223c5caf3a5e067ffd14489f7878d30aa13847da728c0e711da99dfcf291e7e27029a4be724ebddbf26b37e93b13c1cd76e2076d99e648a61d345edd1c349f49c7e46da57b62bbbda7698ac9531e427b61838f433690dcd722754f33fb56cc825a69a1958b7351b4a0ab83e61793529671c86a52782622c96a0bda419ef984c8c682be99cf3e7b01051c4dd9e6e03a0afa3020c983acce952b445f41447bf1320a04cbdd6ae4a843fd6d7f3c5c436e2e50be654352523a2193fcd7a8260393d8c71a124f98bef6ae73c0afa5159022a8ec5fbcee80801156cd9f55d770cba066e5bace1f383a069db082648e9e573a8dbd022e6aa41023f41fda501a7680d53be2333f2070dd10091500552d3bf24996408b56280efd1ada1b017d7b4dcbceb9e8ecfd089438db7ddaa56d9cc519cd78f82876d0bfbc21d82fb6a8229b92534450574cbeac5844bafda971870232140244ea48e4a5d8c9a1031dd7e4a7bf54d8abd50eaf370bc6097d9566604d5c3d16e26f14fcbee63860548b7eb51142575655ff2350f59fd9e1a50e30b8596f16d5b8463401c77fa95ce9fd6eb1e83f873ee4b358d2c364e6494ec42a76c935c1e50094480584d8c527282207f570d180f03f096a8732920993f7d3f6749e42bb2e5556bd6d64dccaf4fd547204115da0711d6f0cb5b690c23a32b7beb222daf302d37565ffb8d1ca7712427de251e170eb69728795f8efb289d72742f65f95d7868176e95e9590a84a18c6222ac01887ee6af92a5283c33c9c3eb3493a678df4be7a6314db4522204fb9b20a940fda6683745d489b7c7c7e8bafe70b096d6fc2fa19bc033b7735b702ea9a159f2e779e3c80d4efdc1646a44f1a4139fe64d7c56da90379395947110623b17ecc98686c95dbd8b6b4a6dfb04c3291d919be7b3b8853cb910a7442c94da846649a8f4201a004d995422b5b168fce258a78780f1eb80cd13dc56f460afd7fa04dd86c93a483453e2c71aa7f007734715ccaabf6b75ea1afb4ccd56a41445f71f084c4e0d2d73cca8b24e439b0bccad4fba615025a7f43dbb8ea5171eaaa1adb056d2333dd34f43a3611a988b4db26cead94e433e63973f7f62d24481b0ac47e6d9e5049f455c2b280e260dcf96d98fb5c46fca7990a52360b9ea0b8324dbdf8b402db7901ef3c605517009ba4ed7b47f762ee162f6388cd2c9301df6ec66eb43062e1a6e069b00aeffac673fee3e2eaa9b6c9a291f1394190d532d92f28cd74df37d59e9750fa7d06881c435c2e61a25cd5170ec5ad26fb172575eabdbf8752d5f4d61afaaddfa7aef45ee8b01544e923308c838ce9bb24deee7483df0fc40c3421e3c14a0d13492b3f5c1c747133bb97cb84af4b948afb4a1377ddd4f2e4d606b0b637810064cdb679263a3a1ab5094b306e44cf5c7e00313b5a938c562d07a0fd75d627051770ca285c9113700efd1b614f1a913bd796b22f1df360ecac02a743b71f3993144da79568e440fcbd76c091fd70768752c3f2fd38cb7ea7e64e735666818f132a878e7dd7259c1738299236d0383385b9b166e17ae34368ac0aa2c90524649004d82e12a715d784d265782a71d3de89ea4862066314c59e8c5b25bfd219676843f5e98e6565648dc122b354357b3440c86efa90dccc2f694adbe5942d6bcf1a0cb4d76ce6b96353425358f6dd66da379815281314a95dfa98ded7a3e3129ecbde815de103d5a37e2c853e47d6490320a3265c320e593ab23dde24bd7273a27b96ae92aeeb9865db8f8238147788e1569c0fa65d7f9d3e06e16e34091ec21004683726520f02b86dfcb5ddb856b3cd13877df945d3ac06e8ca23a8588ac8357c4736e303710188a0edf2f8f6f80921deab3620c5d9c9e8cb2e41b010505433da93948a6932e517d9181a8618ffd06a220c0326ba3511d6a021ce34bf4efd4779ea608d70a5d0517a07a98f2d58c1e33f6874a9ece75f879b3afbbc38d1a86c62c1a4d14433a2594b04a5569d8f555f60db94e35bc6963c44d7c17f41802abf74917c0ecd4719062de262687d22c66308acbd0d15beb122c080a683c80211fbf3395c82ba3c76a9bc05988777cd65e8471d63505899a1c0337aecc5b8bd8ab7934e54396eb7dc54d86df9c0bf152426dd509492745d9977bd66a645dd91d0c23616fbe45063db35aa293b7342f110b8c6e4de39a655c73a851857e4f616a20d4758bf890d6b03e0df9e1ae67b26d9ec8263543d786dde7d0539434cbf4ec5fc139334ea13f1b92df8f39441c4c421617b4a75fb02aeecefeac5b1851087692d6616fa666e189e943ba6ee908056aee03616054f3c5e8f215263982bd3a6f1d89d3e38f5f988de6b72272353755ab8c748270139fa200af93c976a6c80386baea9905ec36339f90f9752e1955142fd24e0ef7c47c20e859f62802dcdc96e477965e8592b09fb98eb84805a6a6a4a12b8ab81995c45e7a5b2d8560ceb959aae0b83131fcd970934096cb6cb4435b08b93baa1d9205b2029b1d0e05453a2e4c79edf82a982d38822ee1b00f6e3901cee7cce1775b88c88ffe8e93f2dc6061c3236fc1acfd1a48960579a1275122392c874931c9b9f648b2d7913b9ea8369fa6660c3e094b565555c80c5990d990d14306eee29e556eecd027766444b33b4047dbffedf4511674d4aa84a537e5d1d72263ced4353f605c3a5d185d88790951a7df189d8228977c5a311a04eadb27d3dfa78bed2d9a4375190aa0fcda6b24d72873abbaded47515ad14dc9e3d0fdbd1a07a803ede808cea954265fd0af60669944269d8588773148542beaf75c15752228c5bbfe3b9d497e76e7fb316ec758434a8ce35459127771f8f8054586e233a278dca19ca8476d7ab0be53ebb15ac642f3ea1099f7e7945b00618bfda0557e499390456e135fa21007bee37bb7d78482724190944ed19291fddd90524cc661ef4aeb978da21dce983a47e9cf0cfaaa9daef5645dad8e8b9780ceef82dae12d86d5dfc8b6529209b68f850c91d48db0837eafefd79fa2a12cc653f5da272e9254a26cba66e2752e2d53d2c2f8113a700c2b0e06f4074a7d879ce56c1d5e8ed328f015a3d52194ee40e121b42d1089bf1c7455b7d8d83f6d761e16a0aa4d3ea675103cb34c31db2cf5b5c380a516149c7cd56dbfdf67898a139f31a34bfc79773106235cdb964985b56ce2a11f2623ef5c46547b3bf5a51f8a9462bb82fa9f93d2e85e475f75f8d6babe4374cbfa43a39f2c057342e43f8d7a94d551d8897f1c277c1a76e6ff1827facdd051d93a0edfee7e0ae54e2ed9490a7ac23e67bcc8c6a2decf9b9364da0e4b7a4c5b3d0418e70bfb8dcea6a8047a4a3b0a7c92fac366db1646f4d9d1fc0108bfcd44a26deab9ccf8dc824f2117ff5be8ec482edb1a6026c249de3947c370c133bbf6973a574e80dce681874657a0715e4ed66fdd8071c23e862f591a3f68517b27ab3344c745e4b69375679a416b9a37c9a30592a11d52b415a60ebb2b48075b64868bf6ed82ef0031ccd35a07bcc04fa4c9bef9b08c793af93ae07f221e1755589668db24ef77a7aed822645256cc34c068f4d901bcdc754288a15dc86f9afced42c2c50c7688923743340a6f974e7c13f5caf1953b9cb7cf24c61f4b996800b5d621c1049b515982760e2ca2f22d8cd4af2dafc3e7277a34f08aab91cc29d8492cc5026120c89ee166710c7c5140c37059620adf1d7fa76e212709e5a978f2a32d0509a4adbdb67428451784ae24794f6f624ec862a51e7bc3b4a4736b1c837455f7aeba323e27de60a3eed0d985746f3fb0d3ecb9100b47092d3b51621be5040ce3306a906a109f6557990e2b0dc2523af8f4e7945b04460d266e13d6fa42a052dc9db017cc34bf70a0d2811742729c746c53ccaef55d957019e9d708c95f753ac8a6b191ff20d0e6d8a7a39e012aa10d5d8ade567a638328883442c25465b33db88e8502ac64924ccee7a95b792b281a5e16172ed7d2be7795cf61e41a941f0b7a1bb9acfabf34738857e23466b00ce59a7db5f44ecd4538d72aee6985e30936a72c6faaa6c9f3ef8bb23c533ca3358b385245ecb312ffd4f9ace6af7847a02df432b781598ae9aa218c37e18739d5ab3c9abb7f9a34794ebfbe42e1cf820fb6775f6499d2080ec30f512657d4dc470b687fb025f54330a6c1184905267bb2b6adb019dd5100cccf67d534ad65e247d1b24239a93ac0ced78ca0aaea052d49b34ec810f888a7ec59c277ecd02bbad38abe683daab4a74e71f11e41c7eb960464018e40687cb0503e9b1a31ca53ad7df714c7dc3808b16882f97cca2d6dc9b163530f9b535f58a35f8a25e462992b70f369aa17dc5c5c6dfa17578515c3ac990ca4d883a3a7cef6ca39de7f52892f1bec3c2d9eaeb62a9707142ed4ea82b5e67764fe1d4b66684a389234234a2a37723d1a0906efdfc0f9df23fb5fc8f6bc2e394a6afad3bb470a14d05c557bb7f3437ce988213386f96693672089a1578592a9d9d6f8322d7375e0ca048e6f653dcf38dfd89f5e2884bb25e270025601691c933352562408891311c7d8d77a648203418d8283c41de8984bc3224a87383f9a1f532159f214824205217e60b348a7a6be25e52d986971de017a225f48dbb6f0355e368b11189d7c4699a839f98aea759f1c6b6b6bc2551ac179fa90804ad94814364658fe74887a975231b435a5b610190b1c8d39724b4177307fc96410ebe2ce6903974b34b0ecc0ca1073e06760c301dc4cb47f66b2559267742ff1cbdf4360e8fdaf82e5dee708f0ee50a12075d21a941834578bdc819e19905964bb0e479974830918294fc8bdad024e073e95a42899f53086430bf8fceb7c7d7bae783a60c1edb37052872c11ced6b668f7e610ef42d4be426545419a006750e3358d913899ad4bce563ef022bb6eb03749bf1a9c0c50204e2f2627630e0d1c2a8460913bbada4fce30108605dd384c49a6375b6addac6a1b940e707e732cf6bd702701b103826ec342ea348d2128cb8ed9d18f463c53863da9a83eb4f2120907d99582216a03eefc24248c236c211da8ba42b805ee9ddd71f76fa8c2a27e50138e6be961c4d87ab0205bc0f5080d8f7757e5744e31d11abf727a5e439bfee091c1948dc828c2dcf382182a3ccda5ee01c84518a074c6db319c48f01e439dda14735b78fa22174eb4b47f376222c72c364bce73d50906e12d4619bd88dfc91aa42518ba81a4ca2c4b7d29711ce751c4a77dcfc2bc2ba4cac81487baf738db0fd9a2d1acc44cc7c66447e7e14898b2c49fc80b92ef42bc5cc7ad1eee3eafe5d494b8247269f7ae7d854cdf786a69f1b437ca5326f880e908dffcc9f4d986c57cb59190d685b028c423445667ff5120bffc8ed5fd0fe2f9151a73f92aa6e8d42b84cfabfdf7318d9e71694c9d77899620a6db222b7cfa6345235e1de98767eaeb5eb51fc51d6c1db44757b1934443e280f8f3be2a80f3e9cd943ff34f98c56edb74e507adb76097e621a3310c336008c26db8212f01599b1357b9fbd017d5b2f73194101c510808ab53b42dfcddab5ffcd2519711850d4a4ead510fc1c570262
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cov_check : (prs ^^^ (prs &&& bad dataD)) = cover dataA := by
  exact Eq.refl (cover dataA)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem inc_check : increasing dataA = true := by exact Eq.refl true
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem prod_check : (block * invF) % product dataA = 1 := by exact Eq.refl 1

def traceV : ℕ := 0x5e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e004f00278013c009e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c011e008f00478023c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f00878043c021e010f01078083c041e020f01078083c041e020f01078083c041e020f01078083c041e020f01078083c041e020f01078083c041e020f01078083c041e020f01078083c041e020f01078085c042e022701238091c048e024701238091c048e024701238091c048e0247014380a1c050e0287014380a1c050e0287014380a1c050e0287014380a1c050e0287014380a1c050e0287018380c1c060e0307018380c1c060e0307018380c2c0616030b018580c2c0616030b018580c2c0616030b018580c2c0616030b018580c4c06260313018980c4c06260313018980c4c06260323019180c8c0a46052302a18150c0a860583034181a0c0d060683034181a0c0d060683034181a0c0d060683034181a0c0d060683034181a0c0d060683034181a0c0d060683034181a0c0d060683034181a0c15060a83054182a0c15060a83058182c0c16060b03058182c0c16060d0306818340c1a060d0306818340c1a060d0306818540c2a0615030a818540c2a0615030a818540c2a0615030a818540c2a0619030c818640c32061a030d018680c38061c030e018700c380a1c050e0287014380a1c050e048702438121c090e048702438121c090e048704438221c110e088704438221c110e088704438221c110e090704838281c140e0a0705038281c140e0c0b06058302c18160c0b06098304c18260c1306098304c18260c15060a83054182a0c15060a83054182a0c16060b03058182c0c160a0b05058282c2416120b09058482c2416120d090684834241a140d0c0686034301a180d0c0686034301a180d0c0706038301c180e0c0706058302c2816140b0a058502c2816140b0a058502c3016180b0c0586034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a180d0c0686034301a280d14068a034501a280d14068a034501a280d14068a034501a280d18068c034601a300d18068c034601a300d280694038a01c500e280714038a01c600e300718039401ca00e500728039401ca00e500728039401ca00e500728039401ca00e500728039401d200ea0075003a801d400ea0075003a801d400ea0075003a801e400f20079003c801e400f20079003c801e400f20079003c801e400f20079003c801e400f2007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800bc005e002f0017800dc006e0037001b800ec0076003b001d800ec0076003b001d800ec0076003b001d800ec0076003b001d800ec0076003b001d800ec0076003b001d800ec0076003b001d800ec0076003b001d800ec007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003d001e800f4007a003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem trace_check : stepsOK dataA traceV = true := by exact Eq.refl true
theorem init_check : state traceV 0 = 126976 := by exact Eq.refl 126976
theorem last_check : state traceV 909 = 47 := by exact Eq.refl 47

end HalfCycle

open HalfCycle

theorem Conjectures.Cuts.Refutec4ff81b870170dc6c153c2e6 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let d := 2^(Nat.log 2 k - 1)
      let r := fun (S : Finset ℕ) (p : ℕ) => (S.filter (fun q => q<p)).card
      let A := P.filter (fun p => r P p < k^3 ∧ n-p ∈ P)
      let m := A.card
      0 < m ∧ ∀ t < m, ∃ f : ℕ → ℕ → ℕ,
        (∀ y ≤ d, f 0 y = d-y) ∧
        (∀ i < m/2, ∃ p ∈ A, r A p = (t+i) % m ∧
           let x := (p/2) % d
           ∀ y ≤ d, f (i+1) y =
             if y=x then min (f i x) (f i (x+1)) else
             if y=x+1 then max (f i x) (f i (x+1)) else f i y) ∧
        ∀ y ≤ d, f (m/2) y = y) := by
  intro h
  have hc := chosen_eq dataA dataD invF cov_check prod_check
  have hm : chosen.card = 1819 := chosen_card inc_check hc
  have hn : 262144 ≤ target := by unfold target; omega
  have he : Even target := ⟨4073337886, by unfold target; omega⟩
  let sel := fun n => (primes n).filter (fun p => rk (primes n) p < 32768 ∧ n-p ∈ primes n)
  have reduce (n : ℕ) (hn : 262144 ≤ n) (he : Even n) (hk : Nat.log 2 n = 32) :
    ∀ t < (sel n).card, ∃ f : ℕ → ℕ → ℕ,
    (∀ y ≤ 16, f 0 y = 16-y) ∧
    (∀ i < (sel n).card/2, ∃ p ∈ sel n, rk (sel n) p = (t+i) % (sel n).card ∧
      let x := (p/2) % 16
      ∀ y ≤ 16, f (i+1) y =
        if y=x then min (f i x) (f i (x+1)) else
        if y=x+1 then max (f i x) (f i (x+1)) else f i y) ∧
    ∀ y ≤ 16, f ((sel n).card/2) y = y := by
      have ht := (h n hn he).2
      dsimp only at ht
      rw [hk,show Nat.log 2 32 = 5 by rfl, show (32:ℕ)^3 = 32768 by rfl] at ht
      exact ht
  have hk : Nat.log 2 target = 32 := Nat.log_eq_of_pow_le_of_lt_pow (by unfold target; change 4294967296 ≤ 8146675772; omega) (by unfold target; change 8146675772 < 8589934592; omega)
  have ht := reduce target hn he hk
  have hec : sel target = chosen := rfl
  rw [hec,hm] at ht
  obtain ⟨f,hf,hstep,hend⟩ := ht 414 (by omega)
  exact fail dataA traceV inc_check hc trace_check init_check last_check f hf hstep hend
