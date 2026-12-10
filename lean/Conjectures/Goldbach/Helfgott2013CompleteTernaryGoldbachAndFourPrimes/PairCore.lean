import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.M00
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic

/- Adapted from the R32S0LeFour proof at revision 33f617a9a.
   Apache License 2.0. The source and changes are documented in the commit. -/
namespace FourPrime

def Triple (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def Four (n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n

theorem small {n : ℕ} (hn : 2 ≤ n) (h : n ≤ 9) : Four n := by
  interval_cases n
  · exact ⟨[2], by decide⟩
  · exact ⟨[3], by decide⟩
  · exact ⟨[2, 2], by decide⟩
  · exact ⟨[5], by decide⟩
  · exact ⟨[3, 3], by decide⟩
  · exact ⟨[7], by decide⟩
  · exact ⟨[3, 5], by decide⟩
  · exact ⟨[2, 7], by decide⟩

theorem of_triple_add {n t : ℕ} (ht : t = 0 ∨ t.Prime)
    (hlt : t ≤ n) (h : Triple (n - t)) : Four n := by
  obtain ⟨p, q, r, hp, hq, hr, he⟩ := h
  refine ⟨[t, p, q, r], by simp, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ht
    · exact .inr hp
    · exact .inr hq
    · exact .inr hr
  · simp only [List.sum_cons, List.sum_nil]
    omega

def BinaryThrough (b : ℕ) : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n ≤ b → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def Pair (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n



theorem periodic_hit (d k j : ℕ) (hj : j < 2 ^ k) :
    (periodic d k).testBit (d * j) = true := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp [periodic]
  | succ k ih =>
    rw [pow_succ] at hj
    simp only [periodic, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2^k
    · exact .inl (ih j h)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, ← Nat.mul_sub]
      exact ⟨decide_eq_true (Nat.mul_le_mul_left d (by omega)), ih _ (by omega)⟩

def strike (w d : ℕ) : ℕ :=
  (periodic d ((w / d).log2 + 1)) <<< ((3*d - 3) / 2)

def compositeBits (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if 3 ≤ d+1 ∧ (d+1) % 2 = 1 then
      strike w (d+1) ||| compositeBits w d else compositeBits w d

theorem included {w i d m : ℕ} (h : 3 ≤ d) (ho : d % 2 = 1) (hm : d ≤ m)
    (hi : (strike w d).testBit i = true) : (compositeBits w m).testBit i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [compositeBits]
    by_cases he : d = m + 1
    · subst d
      rw [ite_eq_left ⟨h, ho⟩, Nat.testBit_or, hi]
      simp
    · have hp := ih (by omega)
      split
      · rw [Nat.testBit_or, hp, Bool.or_true]
      · exact hp

theorem composite_hit {w i m : ℕ} (hw : i < w) (hm : 2*w+1 < (m+1)^2)
    (hn : ¬ (2*i+3).Prime) : (compositeBits w m).testBit i = true := by
  let d := (2*i+3).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hs : d ^ 2 ≤ 2*i+3 := Nat.minFac_sq_le_self (by omega) hn
  have hdm : d ≤ m := by nlinarith
  have hlt : d < 2*i+3 := (Nat.not_prime_iff_minFac_lt (by omega)).mp hn
  obtain ⟨q, hq⟩ : d ∣ 2*i+3 := Nat.minFac_dvd _
  have oddprod : Odd (d*q) := by rw [← hq, Nat.odd_iff]; omega
  obtain ⟨od, oq⟩ := Nat.odd_mul.mp oddprod
  have hd2 := hd.two_le
  rw [Nat.odd_iff] at od oq
  have hd3 : 3 ≤ d := by omega
  have hq3 : 3 ≤ q := by
    by_contra! h
    have : q = 1 := by omega
    rw [this, mul_one] at hq
    omega
  let j := (q-3)/2
  have eq : q = 2*j+3 := by dsimp [j]; omega
  rw [eq, mul_add, mul_left_comm d 2] at hq
  have hi : i = (3*d-3)/2 + d*j := by omega
  have hj : j ≤ w/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  apply included hd3 od hdm
  rw [strike, Nat.testBit_shiftLeft, hi, Nat.add_sub_cancel_left, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), periodic_hit _ _ _ (hj.trans_lt Nat.lt_log2_self)⟩



def source (w m : ℕ) : ℕ :=
  let mask := lowMask w
  mask ^^^ (mask &&& compositeBits w m)

theorem low_bit (w i : ℕ) : (lowMask w).testBit i = decide (i < w) := by
  simp [lowMask, Nat.shiftLeft_eq]

theorem source_sound {w m i : ℕ} (hm : 2*w+1 < (m+1)^2)
    (hi : (source w m).testBit i = true) : (2*i+3).Prime := by
  simp only [source, Nat.testBit_xor, Nat.testBit_and, low_bit] at hi
  by_cases hw : i < w
  · by_contra hn
    simp [hw, composite_hit hw hm hn] at hi
  · simp [hw] at hi

def sums (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => (bits <<< a) ||| sums bits xs

theorem sums_hit {bits i : ℕ} {xs : List ℕ} (h : (sums bits xs).testBit i = true) :
    ∃ a ∈ xs, a ≤ i ∧ bits.testBit (i-a) = true := by
  induction xs with
  | nil => simp [sums] at h
  | cons a xs ih =>
    rw [sums, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at ha
      exact ⟨a, List.mem_cons_self, of_decide_eq_true ha.1, ha.2⟩
    · obtain ⟨b, hb, hbi, ht⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hbi, ht⟩

theorem binary_of_bits {w bits : ℕ} (xs : List ℕ)
    (hs : ∀ i : ℕ, bits.testBit i = true → (2*i+3).Prime)
    (ha : xs.all (fun a => bits.testBit a) = true)
    (hc : sums bits xs &&& lowMask w = lowMask w) : BinaryThrough (2*w+4) := by
  intro n he hl hu
  rw [Nat.even_iff] at he
  by_cases h4 : n = 4
  · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
  let i := (n-6)/2
  have hi : i < w := by dsimp [i]; omega
  have h := congrArg (fun z : ℕ => z.testBit i) hc
  simp only [Nat.testBit_and, low_bit, hi, decide_true, Bool.and_true] at h
  obtain ⟨a, ha', hai, ht⟩ := sums_hit h
  exact ⟨_, _, hs a (List.all_eq_true.mp ha a ha'), hs _ ht, by dsimp [i] at *; omega⟩

theorem periodic_multiple {d k i : ℕ} (hi : (periodic d k).testBit i = true) : d ∣ i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi
    subst i
    exact dvd_zero d
  | succ k ih =>
    simp only [periodic, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact ih hi
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hi
      have hle : d * 2^k ≤ i := of_decide_eq_true hi.1
      have hm := ih hi.2
      have he : i = (i - d * 2^k) + d * 2^k := by omega
      rw [he]
      exact dvd_add hm (dvd_mul_right d _)

theorem strike_not_prime {w d i : ℕ} (hd : 3 ≤ d) (ho : d % 2 = 1)
    (hi : (strike w d).testBit i = true) : ¬ (2*i+3).Prime := by
  rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true] at hi
  have hle : (3*d-3)/2 ≤ i := of_decide_eq_true hi.1
  obtain ⟨j, hj⟩ := periodic_multiple hi.2
  have hshift : 2*((3*d-3)/2) = 3*d-3 := by omega
  have he : 2*i+3 = d*(2*j+3) := by
    rw [mul_add, mul_left_comm d 2]
    omega
  rw [he]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem compositeBits_not_prime {w m i : ℕ}
    (hi : (compositeBits w m).testBit i = true) : ¬ (2*i+3).Prime := by
  induction m with
  | zero => simp [compositeBits] at hi
  | succ m ih =>
    rw [compositeBits] at hi
    split at hi
    next h =>
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact hi.elim (strike_not_prime h.1 h.2) ih
    next => exact ih hi

def slimComposite (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if 3 ≤ d+1 ∧ (d+1) % 2 = 1 ∧
      (compositeBits 4096 91).testBit ((d+1-3)/2) = false then
      strike w (d+1) ||| slimComposite w d else slimComposite w d

def slimSource (w m : ℕ) : ℕ :=
  let mask := lowMask w
  mask ^^^ (mask &&& slimComposite w m)

theorem slim_included {w i d m : ℕ} (hd : d.Prime) (h3 : 3 ≤ d)
    (ho : d % 2 = 1) (hm : d ≤ m) (hi : (strike w d).testBit i = true) :
    (slimComposite w m).testBit i = true := by
  have hs : (compositeBits 4096 91).testBit ((d-3)/2) = false := by
    cases h : (compositeBits 4096 91).testBit ((d-3)/2) with
    | false => rfl
    | true =>
      have hn := compositeBits_not_prime h
      have he : 2*((d-3)/2)+3 = d := by omega
      rw [he] at hn
      exact (hn hd).elim
  induction m with
  | zero => omega
  | succ m ih =>
    rw [slimComposite]
    by_cases he : d = m+1
    · subst d
      rw [ite_eq_left ⟨h3, ho, hs⟩, Nat.testBit_or, hi]
      simp
    · have hp := ih (by omega)
      split
      · rw [Nat.testBit_or, hp, Bool.or_true]
      · exact hp

theorem slimSource_sound {w m i : ℕ} (hm : 2*w+1 < (m+1)^2)
    (_hm' : m ≤ 8193) (hi : (slimSource w m).testBit i = true) : (2*i+3).Prime := by
  simp only [slimSource, Nat.testBit_xor, Nat.testBit_and, low_bit] at hi
  by_cases hw : i < w
  · by_contra hn
    let d := (2*i+3).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hs : d^2 ≤ 2*i+3 := Nat.minFac_sq_le_self (by omega) hn
    have hdm : d ≤ m := by nlinarith
    have hlt : d < 2*i+3 := (Nat.not_prime_iff_minFac_lt (by omega)).mp hn
    obtain ⟨q, hq⟩ : d ∣ 2*i+3 := Nat.minFac_dvd _
    have oddprod : Odd (d*q) := by rw [← hq, Nat.odd_iff]; omega
    obtain ⟨od, oq⟩ := Nat.odd_mul.mp oddprod
    have hd2 := hd.two_le
    rw [Nat.odd_iff] at od oq
    have hd3 : 3 ≤ d := by omega
    have hq3 : 3 ≤ q := by
      by_contra! h
      have : q = 1 := by omega
      rw [this, mul_one] at hq
      omega
    let j := (q-3)/2
    have eq : q = 2*j+3 := by dsimp [j]; omega
    rw [eq, mul_add, mul_left_comm d 2] at hq
    have hie : i = (3*d-3)/2 + d*j := by omega
    have hj : j ≤ w/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hit : (strike w d).testBit i = true := by
      rw [strike, Nat.testBit_shiftLeft, hie, Nat.add_sub_cancel_left, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), periodic_hit _ _ _ (hj.trans_lt Nat.lt_log2_self)⟩
    simp [hw, slim_included hd hd3 od hdm hit] at hi
  · simp [hw] at hi

theorem primes_of_coprime {xs : List ℕ} {d : ℕ}
    (hc : Nat.Coprime xs.prod (Nat.factorialBinarySplitting d))
    (hb : ∀ p ∈ xs, 2 ≤ p ∧ p < (d + 1)^2) :
    ∀ p ∈ xs, p.Prime := by
  intro p hp
  obtain ⟨hp2, hps⟩ := hb p hp
  have hcp : Nat.Coprime p d.factorial := by
    rw [Nat.factorial_eq_factorialBinarySplitting]
    exact hc.of_dvd_left (List.dvd_prod hp)
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp2, ?_⟩
  intro m hm hms hmp
  have hmd : m ≤ d := by
    have := Nat.sqrt_lt'.mpr hps
    omega
  have hd : m ∣ d.factorial := Nat.dvd_factorial (by omega) hmd
  have he : m = 1 := (hcp.of_dvd_left hmp).eq_one_of_dvd hd
  omega

end FourPrime
