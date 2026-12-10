import Conjectures.Goldbach.R32S0LeFour.Raw
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic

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

def periodic (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => let a := periodic d k; a ||| (a <<< (d * 2^k))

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

def lowMask (w : ℕ) : ℕ := (1 <<< w) - 1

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

namespace Raw

theorem shifts_hit {bits i : ℕ} {xs : List ℕ} (h : (shifts bits xs).testBit i = true) :
    ∃ a ∈ xs, bits.testBit (a+i) = true := by
  induction xs with
  | nil => simp [shifts] at h
  | cons a xs ih =>
    rw [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with ha | h
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b,hb,ht⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, ht⟩

/-- A hit one slot earlier uses the larger of the two certified primes.
    This fills both slots with exact two-prime representations. -/
def expand (bits : ℕ) : ℕ := bits ||| (bits <<< 1)

def Within (lo hi : ℕ) : Prop :=
  ∀ e : ℕ, Even e → lo ≤ e → e < hi → Pair e ∨ Pair (e-2)

theorem combine {a b c : ℕ} (u : Within a b) (v : Within b c) : Within a c := by
  intro e he hl hu
  rcases lt_or_ge e b with h | h
  · exact u e he hl h
  · exact v e he h hu

def spread (bits : ℕ) : ℕ :=
  let z := expand bits
  z ||| (z <<< 2) ||| (z <<< 5)

theorem spread_hit {bits i : ℕ} (h : (spread bits).testBit i = true) :
    ∃ t : ℕ, (t = 0 ∨ t = 2 ∨ t = 5) ∧ t ≤ i ∧ (expand bits).testBit (i-t) = true := by
  simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact ⟨0, .inl rfl, Nat.zero_le _, h⟩
  · exact ⟨2, .inr (.inl rfl), h⟩
  · exact ⟨5, .inr (.inr rfl), h⟩

theorem good_sound {bits M d width lo code e : ℕ}
    (hs : ∀ i : ℕ, bits.testBit i = true → (2*i+3).Prime)
    (hm : Nat.factorialBinarySplitting d ∣ M^e)
    (hc : fastRow (spread bits) M d width lo code = true) (he : lo % 2 = 0) : Within lo (lo+2*width) := by
  simp only [fastRow, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hg := Nat.coprime_iff_gcd_eq_one.mpr hc.1.2
  have hp := primes_of_coprime ((hg.pow_right e).of_dvd_right hm)
    (fun p h => of_decide_eq_true (List.all_eq_true.mp hc.1.1 p h))
  intro e hev hl hu
  have he' := Nat.even_iff.mp hev
  let j := (e-lo)/2
  have hj : j < width := by dsimp [j]; omega
  have heq : e = lo + 2*j := by dsimp [j]; omega
  have hb := congrArg (fun z : ℕ => z.testBit j) hc.2
  simp only [Nat.testBit_and, show lowMask width = FourPrime.lowMask width from rfl, low_bit, hj, decide_true, Bool.and_true] at hb
  obtain ⟨a, ha, hit⟩ := shifts_hit hb
  obtain ⟨t, ht, ht', hq⟩ := spread_hit hit
  let p := lo - (2*a+3)
  have hlo : 2 ≤ p := (hp p (List.mem_flatMap.mpr ⟨a, ha, by simp [p]⟩)).two_le
  have hpt : (p+2*t).Prime := by
    apply hp
    apply List.mem_flatMap.mpr
    refine ⟨a, ha, ?_⟩
    rcases ht with rfl | rfl | rfl <;> simp [p]
  rw [expand, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true] at hq
  rcases hq with h | ⟨hpos,h⟩
  · exact .inl ⟨_,_,hpt,hs _ h,by dsimp [p] at *; omega⟩
  · have := of_decide_eq_true hpos
    exact .inr ⟨_,_,hpt,hs _ h,by dsimp [p] at *; omega⟩

theorem test_sound {bits M d width lo e : ℕ} {rs : List ℕ}
    (hs : ∀ i : ℕ, bits.testBit i = true → (2*i+3).Prime)
    (hm : Nat.factorialBinarySplitting d ∣ M^e)
    (hc : fastTest (spread bits) M d width lo rs = true) (he : lo % 2 = 0) :
    Within lo (lo+2*width*rs.length) := by
  induction rs generalizing lo with
  | nil =>
    intro e _ hl hu
    simp at hu
    omega
  | cons r rs ih =>
    rw [fastTest, Bool.and_eq_true] at hc
    have hh := combine (good_sound hs hm hc.1 he) (ih hc.2 (by omega))
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
    exact hh


theorem range_sound {lo hi : ℕ} (h : RangeOK lo hi)
    (hs : spreadData = spread (slimSource 8388608 4096))
    (hm : Nat.factorialBinarySplitting 790571 ∣ primeData ^ 790571) : Within lo hi := by
  intro e he hl hu
  refine h (fun t => Even t → Pair t ∨ Pair (t-2)) ?_ e hl hu he
  intro a xs ht ha n hn hnu hev
  rw [hs] at ht
  exact test_sound (fun _ => slimSource_sound (by decide) (by decide)) hm ht ha n hev hn hnu

end Raw

end FourPrime
