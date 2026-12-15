import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






namespace FastBitmaskSieve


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


def sieve : List ℕ → ℕ
  | [] => 3
  | a :: l =>
    let d := a % 212 + 2
    compRow 16000 d ||| shiftCompRow 16000 1356722 d ||| sieve l

theorem clearBit {x : ℕ} (hx : x < 16000) (p : x.Prime) (q : (1356722-x).Prime)
    (l : List ℕ) : (sieve l).testBit x = false := by
  induction l with
  | nil =>
    have hx2 := p.two_le
    have hh : 2^2 ≤ 2^x := Nat.pow_le_pow_right (by omega) hx2
    have he : 3 / 2^x = 0 := Nat.div_eq_of_lt (by omega)
    simp [sieve, Nat.testBit, Nat.shiftRight_eq_div_pow, he]
  | cons a l ih =>
    simp only [sieve, Nat.testBit_or, ih, Bool.or_false]
    by_contra! h
    have ht := Bool.eq_true_of_not_eq_false h
    rw [Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · exact not_prime_of_testBit_compRow (by omega) h1 p
    · exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h2 q

def candidates : ℕ :=
  let m := (1 <<< 16000 : ℕ)-1
  m &&& (m ^^^ sieve [0,1,3,5,9,11,15,17,21,27,29,35,39,41,45,51,57,59,65,
    69,71,77,81,87,95,99,101,105,107,111,125,129,135,137,147,149,155,161,
    165,171,177,179,189,191,195,197,209])

theorem marked {x : ℕ} (hx : x < 16000) (p : x.Prime) (q : (1356722-x).Prime) :
    candidates.testBit x = true := by
  simp only [candidates, Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hx, decide_true, clearBit hx p q]
  rfl

def spread (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread m k ||| (m >>> (k+1))

def triples (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => triples m k ||| (m &&& spread m k &&& (m >>> (k+1)))

theorem certificate : triples candidates 38 = 0 := by rfl

theorem nearBit {m x y : ℕ} (h : m.testBit y = true) (lt : x < y)
    (k : ℕ) (le : y ≤ x+k) : (spread m k).testBit x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true]
    by_cases h' : y ≤ x+k
    · exact Or.inl (ih h')
    · right
      rw [Nat.testBit_shiftRight, show k+1+x = y by omega, h]

theorem tripleBit {m x y z : ℕ} (a : m.testBit x = true) (b : m.testBit y = true)
    (c : m.testBit z = true) (ab : x < y) (bc : y < z)
    (k : ℕ) (le : z ≤ x+k) : (triples m k).testBit x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [triples, Nat.testBit_or, Bool.or_eq_true]
    by_cases h' : z ≤ x+k
    · exact Or.inl (ih h')
    · right
      rw [Nat.testBit_and, Nat.testBit_and, a, nearBit b ab k (by omega),
        Nat.testBit_shiftRight, show k+1+x = z by omega, c]
      rfl

def hits (t : ℕ) := (Finset.range 8000).filter (fun i =>
  (Nat.Prime (2*i+1) ∧ Nat.Prime (1356722-(2*i+1))) ∧ i ≤ t ∧ t < i+20)

theorem sorted {t i j k : ℕ} (a : i ∈ hits t) (b : j ∈ hits t) (c : k ∈ hits t) :
    ¬ (i < j ∧ j < k) := by
  rintro ⟨ij,jk⟩
  simp only [hits, Finset.mem_filter, Finset.mem_range] at a b c
  have h := tripleBit (marked (by omega) a.2.1.1 a.2.1.2)
    (marked (by omega) b.2.1.1 b.2.1.2) (marked (by omega) c.2.1.1 c.2.1.2)
    (by omega) (by omega) 38 (by omega)
  simp [certificate] at h

theorem bound (t : ℕ) : (hits t).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,a,b,c,d,e,f⟩ := Finset.two_lt_card_iff.mp h
  have h1 := sorted a b c
  have h2 := sorted a c b
  have h3 := sorted b a c
  have h4 := sorted b c a
  have h5 := sorted c a b
  have h6 := sorted c b a
  omega

def play : ℕ → ℕ
  | 0 => 0
  | t+1 => max ((hits t).card-1) (play t)

theorem small (t : ℕ) : play t ≤ 1 := by
  induction t with
  | zero => simp [play]
  | succ t ih =>
    have := bound t
    rw [play]
    omega

theorem total (n : ℕ) :
    (∑ t ∈ Finset.range n, Nat.dist (play (t+1)) (play t)) = play n := by
  induction n with
  | zero => simp [play]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.dist, play]
    omega

end FastBitmaskSieve

open FastBitmaskSieve


theorem Conjectures.Cuts.Refute331f7e69a5b8c10c5ab67c78 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let hit := fun i : ℕ => Nat.Prime (2*i+1) ∧ Nat.Prime (n-(2*i+1))
        let T := k^3
        let load := fun t : ℕ => ((Finset.range T).filter
          (fun i => hit i ∧ i ≤ t ∧ t < i+k)).card
        ∀ y : ℕ → ℕ, y 0 = 0 →
          (∀ t < T+k-1, y (t+1) = max (load t-1) (min (load t+1) (y t))) →
          k ≤ 4*(∑ t ∈ Finset.range (T+k-1), Nat.dist (y (t+1)) (y t))) := by
  intro claim
  have h := claim 20 (by omega) 1356722 (by omega) (by omega)
    ⟨678361, by omega⟩ play rfl (by
      intro t _
      change play (t+1) = max ((hits t).card-1) (min ((hits t).card+1) (play t))
      rw [min_eq_right (by have := small t; omega)]
      rfl)
  have low (n : ℕ) : ¬ 20 ≤ 4 * (∑ t ∈ Finset.range n, Nat.dist (play (t+1)) (play t)) := by
    rw [total]
    have := small n
    omega
  exact low (20^3+20-1) h
