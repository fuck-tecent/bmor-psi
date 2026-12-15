import Mathlib
namespace FibMask
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

def sieve : ℕ → ℕ
  | 0 => 3
  | j+1 => let d := j+2
           sieve j ||| (pat d 14 <<< (2*d))
def primes := (2^16546 - 1) ^^^ (sieve 132 &&& (2^16546-1))
def merge (x y : ℕ × ℕ) := (x.1*y.2 + x.2*y.1, x.2*y.2)
def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => if b % 2 = 1 then (1, f a) else (0,1)
  | k+1, a, b => if b = 0 then (0,1) else
    merge (tree f k a (b % (2^(2^k)))) (tree f k (a+2^k) (b >>> (2^k)))
def den (x : ℕ × ℕ) := if x.2 = 0 then 1 else x.2 / Nat.gcd x.2 x.1
def low := (primes % (2^8274)) >>> 3
def high := primes >>> 8274
def raw (t : ℕ) := tree (fun p => 16546+2*t-p) 14 3 low
def big := (tree id 14 8274 high).2
def core := Nat.gcd big (den (raw 0))
lemma sieve_hit (p j : ℕ) (hp : p < 16546) :
    (sieve j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩
  | succ j ih =>
    simp only [sieve, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, pattern (j+2) _ _ (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|⟨h,-,he⟩)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h,(Nat.dvd_sub_iff_left h (dvd_mul_left _ _)).mp he⟩
    · rintro (h|⟨d,h,h',he,hv⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d
        exact .inr ⟨he,by norm_num; omega,(Nat.dvd_sub_iff_left he (dvd_mul_left _ _)).mpr hv⟩
      · exact .inl (.inr ⟨d,h,by omega,he,hv⟩)

lemma correct (p : ℕ) : primes.testBit p = true ↔ p < 16546 ∧ p.Prime := by
  simp only [primes, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 16546
  · simp [hp, ← Bool.not_eq_true, sieve_hit p 132 hp]
    constructor
    · rintro ⟨h, he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 16546 ≤ 133 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt];decide
      exact he d hd (by omega) (by omega) hv
    · intro a
      refine ⟨a.two_le, fun d hd _ h hv => ?_⟩
      have := a.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]

def block (k a b : ℕ) := (Ico a (a+2^k)).filter (fun p => b.testBit (p-a))

lemma splitBlock (k a b : ℕ) :
    block (k+1) a b = block k a (b % (2^(2^k))) ∪ block k (a+2^k) (b >>> (2^k)) := by
  ext p
  simp only [block, mem_filter, mem_Ico, mem_union, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq, pow_succ]
  generalize (2:ℕ)^k = m
  by_cases h : a+m ≤ p
  · rw [show m+(p-(a+m)) = p-a by omega]; grind
  · grind
lemma tree_ok (f : ℕ → ℕ) (k a b : ℕ) (hf : ∀ p ∈ block k a b, f p ≠ 0) :
    (tree f k a b).2 = ∏ p ∈ block k a b, f p ∧
    (tree f k a b).2 ≠ 0 ∧
    ((tree f k a b).1 : ℚ) / (tree f k a b).2 =
      ∑ p ∈ block k a b, (1:ℚ) / f p := by
  induction k generalizing a b with
  | zero =>
    by_cases h : b % 2 = 1
    · have he : block 0 a b = {a} := by
        simp [block, Nat.Ico_succ_singleton, filter_singleton, Nat.testBit_zero,h]
      rw [he] at hf ⊢
      simp [tree,h,hf a (by simp)]
    · simp [tree,h,block,Nat.Ico_succ_singleton,filter_singleton,Nat.testBit_zero]
  | succ k ih =>
    by_cases h : b = 0
    · subst b
      simp [tree,block]
    rw [splitBlock] at hf ⊢
    let s := block k a (b % (2^(2^k)))
    let t := block k (a+2^k) (b >>> (2^k))
    have hd : Disjoint s t := by
      refine disjoint_left.mpr fun p hp hq => ?_
      exact (not_le_of_gt (mem_Ico.mp (mem_filter.mp hp).1).2)
        (mem_Ico.mp (mem_filter.mp hq).1).1
    obtain ⟨x,y,z⟩ := ih a (b % (2^(2^k))) (fun p hp => hf p (mem_union_left _ hp))
    obtain ⟨u,v,w⟩ := ih (a+2^k) (b >>> (2^k)) (fun p hp => hf p (mem_union_right _ hp))
    rw [tree, ite_eq_right h, prod_union hd, sum_union hd, ← x, ← u, ← z, ← w]
    refine ⟨rfl, mul_ne_zero y v, ?_⟩
    simp only [merge,Nat.cast_add,Nat.cast_mul]
    rw [div_add_div _ _ (by exact_mod_cast y) (by exact_mod_cast v)]

lemma den_eq (x : ℕ × ℕ) : (((x.1:ℚ) / x.2)).den = den x := by
  have h := Rat.den_mkRat (x.1:ℤ) x.2
  rw [← Rat.divInt_ofNat, Rat.divInt_eq_div] at h
  simpa [den] using h

lemma low_eq : block 14 3 low = (Icc 3 8273).filter Nat.Prime := by
  ext p
  simp only [block, low, mem_filter, mem_Ico, mem_Icc, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, correct]
  by_cases h : 3 ≤ p
  · rw [Nat.add_sub_of_le h]
    norm_num
    grind
  · grind

set_option maxRecDepth 4096 in
lemma high_eq : block 14 8274 high = (Ioo 8273 16546).filter Nat.Prime := by
  suffices aux : ∀ b : ℕ, (∀ p, b.testBit p = true ↔ p < 16546 ∧ p.Prime) →
      block 14 8274 (b >>> 8274) = (Ioo 8273 16546).filter Nat.Prime from aux _ correct
  intro b hb
  ext p
  simp only [block, mem_filter, mem_Ico, mem_Ioo, Nat.testBit_shiftRight, hb]
  by_cases h : 8274 ≤ p
  · rw [Nat.add_sub_of_le h]
    exact ⟨fun h => ⟨⟨by omega,h.2.1⟩,h.2.2⟩, fun h => ⟨⟨by omega,by norm_num;omega⟩,h.1.2,h.2⟩⟩
  · exact ⟨fun e => (h e.1.1).elim, fun e => (h e.1.1).elim⟩

lemma Q_eq : (∏ p ∈ (Ioo 8273 16546).filter Nat.Prime, p) = big := by
  rw [← high_eq]
  exact (tree_ok id 14 8274 high (fun p hp =>
    (mem_filter.mp (high_eq ▸ hp)).2.ne_zero)).1.symm

def scan : ℕ → ℕ → ℕ → List ℕ
  | 0,a,b => if b % 2 = 1 then [a] else []
  | k+1,a,b => if b = 0 then [] else
    scan k a (b % (2^(2^k))) ++ scan k (a+2^k) (b >>> (2^k))
def ps := scan 14 3 low
def run := ps.foldl (fun (u : ℤ × ℤ) p =>
    ((0 + if Nat.gcd big (16546-p) = 1 then (0:ℤ) else 1)*u.1 - u.2,u.1)) (4,-7)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma small : run.1^2+run.2^2 ≤ (2:ℤ)^14 * (4^2+(-7)^2) := by decide +kernel

lemma scan_eq (k a b : ℕ) : (block k a b).sort (· ≤ ·) = scan k a b := by
  induction k generalizing a b with
  | zero =>
    by_cases h : b % 2 = 1 <;>
      simp [scan,block,Nat.Ico_succ_singleton,filter_singleton,Nat.testBit_zero,h]
  | succ k ih =>
    by_cases h : b = 0
    · subst b; simp [scan, block]
    rw [scan, ite_eq_right h, ← ih, ← ih, splitBlock]
    apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _)
    · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
      refine ⟨(sortedLT_sort _).pairwise, (sortedLT_sort _).pairwise, ?_⟩
      intro i hi j hj
      exact lt_of_lt_of_le (mem_Ico.mp (mem_filter.mp ((mem_sort _).mp hi)).1).2
        (mem_Ico.mp (mem_filter.mp ((mem_sort _).mp hj)).1).1
    · simp

lemma list_eq : ((Icc 3 8273).filter Nat.Prime).sort (· ≤ ·) = ps := by
  rw [← low_eq]
  exact scan_eq _ _ _
end FibMask
open FibMask


theorem Conjectures.Cuts.Refute485e1ce788278bc9d97c6ac7 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let L := ((Finset.Icc 3 (n/2)).filter Nat.Prime).sort (· ≤ ·)
      let Q := ∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q
      let V := fun p : ℕ => if Nat.gcd Q (n-p) = 1 then (0:ℤ) else 1
      let T := fun (a : ℤ) (R : List ℕ) (x y : ℤ) =>
        R.foldl (fun (u : ℤ × ℤ) p => ((a + V p)*u.1 - u.2, u.1)) (x,y)
      ∀ x y : ℤ, |x| ≤ (k:ℤ) → |y| ≤ (k:ℤ) → (x ≠ 0 ∨ y ≠ 0) →
        let u := T 0 L x y
        (2:ℤ)^k * (x^2+y^2) < u.1^2+u.2^2) := by

  intro h
  have e : Nat.log 2 16546 = 14 := (Nat.log_eq_iff (.inl (by decide))).mpr (by decide)
  specialize h 16546 (by decide) ⟨8273,rfl⟩
  simp only [e, show 16546 / 2 = (8273:ℕ) by rfl] at h
  rw [list_eq, Q_eq] at h
  specialize h 4 (-7) (by norm_num) (by norm_num) (by norm_num)
  have hc := small
  unfold FibMask.run at hc
  exact (not_lt_of_ge hc) h
