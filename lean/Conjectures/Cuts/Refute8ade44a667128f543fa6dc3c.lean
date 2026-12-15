import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat


namespace Coupled
open Finset
-- Geometric sieve adapted from MedianSieve and Dusart1999ExplicitNthPrimeBounds.
def mkPat (W p : ℕ) : ℕ :=
  let m := W / p + 1
  ((1 <<< (p * m)) - 1) / ((1 <<< p) - 1)


def mark (back : Bool) (d : ℕ) : ℕ :=
  mkPat 65536 d <<< (if back then 471292 % d else 2*d)

def sweep (back : Bool) : ℕ → ℕ → ℕ
  | 0, a => mark back a
  | r+1, a => sweep back r a ||| sweep back r (a + 2 ^ r)

def low (w : ℕ) : ℕ := (1 <<< w) - 1
def hits := low 57593 &&& (low 57593 ^^^ (low 5 ||| sweep false 10 2))
def comp := sweep true 10 2
lemma geom_quot_succ (p m : ℕ) (hp : 0 < p) :
    (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
      ((2 ^ (p * m) - 1) / (2 ^ p - 1)) * 2 ^ p + 1 := by
  have hd : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    omega
  have hstep : ∀ k : ℕ, 2 ^ (p * (k + 1)) - 1 = (2 ^ (p * k) - 1) * 2 ^ p + (2 ^ p - 1) := by
    intro k
    have ha : 1 ≤ 2 ^ (p * k) := Nat.one_le_pow _ _ (by decide)
    have hb : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    zify [ha, hb, show 1 ≤ 2 ^ (p * k) * 2 ^ p from Nat.mul_pos ha hb]
    ring
  have hdvd : (2 ^ p - 1) ∣ (2 ^ (p * m) - 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      exact Nat.dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  rw [hstep m, hq]
  have h2 : (2 ^ p - 1) * q * 2 ^ p + (2 ^ p - 1) = (2 ^ p - 1) * (q * 2 ^ p + 1) := by ring
  rw [h2, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]

lemma geom_quot_testBit (p m i : ℕ) (hp : 0 < p) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = (decide (i < p * m) && decide (i % p = 0)) := by
  induction m generalizing i with
  | zero => simp
  | succ k ih =>
    rw [geom_quot_succ p k hp]
    set q := (2 ^ (p * k) - 1) / (2 ^ p - 1)
    by_cases hi : i < p
    · have hdiv_eq : (q * 2 ^ p + 1) / 2 ^ i = q * 2 ^ (p - i) + 1 / 2 ^ i := by
        have hp_eq : p = (p - i) + i := by omega
        have hmul : q * 2 ^ p = 2 ^ i * (q * 2 ^ (p - i)) := by
          rw [mul_left_comm, ← pow_add, add_comm i, ← hp_eq]
        rw [hmul, Nat.mul_add_div (pow_pos (by decide : 0 < 2) i)]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
      by_cases hi0 : i = 0
      · subst hi0
        have h2d : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne'
        have heven : (q * 2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d q)
        have hmod1 : (q * 2 ^ p + 1) % 2 = 1 := by omega
        simp [hp, hmod1]
      · have hpi : 1 ≤ p - i := by omega
        have h2d : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
        have h1d : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow hi0 (by decide))
        rw [h1d, add_zero]
        have heven : (q * 2 ^ (p - i)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d q)
        have hmod : i % p = i := Nat.mod_eq_of_lt hi
        simp [heven, hmod, hi0]
    · have hge : p ≤ i := by omega
      have hdiv_eq : (q * 2 ^ p + 1) / 2 ^ i = q / 2 ^ (i - p) := by
        have hi_eq : i = p + (i - p) := by omega
        conv_lhs => rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : (q * 2 ^ p + 1) / 2 ^ p = q := by
          rw [mul_comm q (2 ^ p), Nat.mul_add_div (pow_pos (by decide : 0 < 2) p),
            Nat.div_eq_of_lt (Nat.one_lt_pow hp.ne' (by decide)), add_zero]
        rw [h1]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq, ih (i - p)]
      have hlt_iff : i - p < p * k ↔ i < p * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hmod_iff : (i - p) % p = 0 ↔ i % p = 0 := by
        have : i = (i - p) + p := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
      simp [hlt_iff, hmod_iff]

lemma shifted {i d : ℕ} (hi : i < 65536) (hd : 0 < d) (s : ℕ) :
    (mkPat 65536 d <<< s).testBit i = true ↔ s ≤ i ∧ s % d = i % d := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  unfold mkPat
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [geom_quot_testBit d _ _ hd, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    and_iff_right (lt_of_le_of_lt (Nat.sub_le i s) (hi.trans (Nat.lt_mul_div_succ _ hd))),
    ← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' h]
  rfl

lemma sweep_spec (back : Bool) (r a i : ℕ) :
    (sweep back r a).testBit i = true ↔ ∃ d, a ≤ d ∧ d < a + 2^r ∧ (mark back d).testBit i = true := by
  induction r generalizing a with
  | zero =>
    rw [sweep, pow_zero]
    exact ⟨fun h => ⟨a, le_rfl, by omega, h⟩, by
      rintro ⟨d, hd, hd', hh⟩
      rwa [show a = d by omega]⟩
  | succ r ih =>
    rw [sweep, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩) <;> exact ⟨d, by omega, by omega, h3⟩
    · rintro ⟨d, h1, h2, h3⟩
      by_cases h : d < a + 2^r
      · exact Or.inl ⟨d, h1, h, h3⟩
      · exact Or.inr ⟨d, by omega, by omega, h3⟩

lemma low_spec (w i : ℕ) : (low w).testBit i = decide (i < w) := by
  rw [low, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

lemma small_factor {x : ℕ} (hx : 2 ≤ x) (hu : x ≤ 471292) :
    x.Prime ↔ ¬ ∃ d, 2 ≤ d ∧ d < 1026 ∧ 2*d ≤ x ∧ d ∣ x := by
  constructor
  · rintro hp ⟨d, hd, _, hdx, hv⟩
    have := hp.eq_one_or_self_of_dvd d hv
    omega
  · intro h
    refine Nat.prime_def_le_sqrt.mpr ⟨hx, fun d hd hl hv => ?_⟩
    have hs : Nat.sqrt 471292 < 1026 := Nat.sqrt_lt.mpr (by omega)
    have hsq := Nat.le_sqrt.mp hl
    exact h ⟨d, hd, lt_of_le_of_lt (hl.trans (Nat.sqrt_le_sqrt hu)) hs,
      (Nat.mul_le_mul_right d hd).trans hsq, hv⟩

lemma front_spec {i : ℕ} (hi : i < 57593) (h5 : 5 ≤ i) :
    ¬ (sweep false 10 2).testBit i = true ↔ Nat.Prime i := by
  rw [small_factor (by omega : 2 ≤ i) (by omega), sweep_spec]
  apply not_congr
  refine exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => ?_
  change (mkPat 65536 d <<< (2*d)).testBit i = true ↔ _
  rw [shifted (by omega : i < 65536) (by omega : 0 < d), Nat.mul_mod_left,
    eq_comm (a := 0), Nat.dvd_iff_mod_eq_zero]

lemma hits_spec (i : ℕ) :
    hits.testBit i = true ↔ i < 57593 ∧ 5 ≤ i ∧ Nat.Prime i := by
  rw [hits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, low_spec]
  by_cases hi : i < 57593
  · simp only [decide_eq_true hi, true_and, Bool.true_xor, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.testBit_or, Bool.or_eq_true, low_spec, decide_eq_true_eq,
      not_or, not_lt]
    rw [and_iff_right hi]
    exact and_congr_right fun h5 => front_spec hi h5
  · simp only [hi, decide_false, Bool.false_eq_true, false_and]

lemma comp_spec {i : ℕ} (hi : i < 65536) :
    ¬ comp.testBit i = true ↔ Nat.Prime (471292-i) := by
  rw [small_factor (by omega : 2 ≤ 471292-i) (by omega), comp, sweep_spec]
  apply not_congr
  refine exists_congr fun d => and_congr_right fun hd => ?_
  change (d < 1026 ∧ (mkPat 65536 d <<< (471292 % d)).testBit i = true) ↔ _
  refine and_congr_right fun hd' => ?_
  rw [shifted hi (by omega : 0 < d), Nat.mod_mod, and_iff_right (by omega : 2*d ≤ 471292-i),
    ← Nat.modEq_iff_dvd' (by omega : i ≤ 471292)]
  change (_ ∧ _) ↔ i % d = 471292 % d
  exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ Nat.mod_le i d, h.symm⟩⟩

def back := low 57593 &&& (low 57593 ^^^ comp)
def scan (x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun i v => v ^^^ (v <<< (2^i))) 16
def carry (x : ℕ) := x &&& (scan x <<< 1)
def dig (k x p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f a => 2*f (carry a) + ((scan a).testBit p).toNat) k x
def forceArg (f : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℕ) (f 0) (fun i _ => f (i+1)) n
def bucket (k x b r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ j => if j = 0 then low 57593 else 0)
    (fun _ f a w j =>
      let z := scan a
      let g := forceArg (f (carry a) (2*w))
      (g j ^^^ (g j &&& z)) ||| (g ((j + 36 - (w % 36)) % 36) &&& z)) k x b r
def cert (k x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a)
    (fun _ f a =>
      ((scan a ^^^ (a ^^^ (scan a <<< 1))) &&& low 57593) ||| f (carry a)) k x
def unionBits (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v ||| f i) n

def hole (i j : ℕ) : Bool := (59430493404111042980845183007 : ℕ).testBit (12*i+j)
def invalid := unionBits 8 fun i => unionBits 12 fun j =>
  if hole i j then hits &&& back &&& bucket 13 hits 1 (23+i) &&& bucket 13 back 1 (14-j)
  else 0
lemma cutoff : dig 13 hits 57592 = 5832 := Eq.refl _
lemma ch : cert 13 hits = 0 := Eq.refl _
lemma cb : cert 13 back = 0 := Eq.refl _
lemma clean : invalid = 0 := Eq.refl _

def vacant (i j : ℕ) : Bool := decide (i < 8) && decide (j < 12) && hole i j

def loss (t i j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun u v => (vacant u v).toNat)
    (fun _ f u v =>
      if vacant u v then
        min (f u v + f (u+1) (v+1)) (f (u+1) v + f u (v+1))
      else 0) t i j

lemma loss_val : loss 18 0 0 = 2687 := Eq.refl _

def cnt (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => cnt x p + (x.testBit p).toNat

lemma carry_count (x : ℕ)
    (h : (scan x ^^^ (x ^^^ (scan x <<< 1))) &&& low 57593 = 0)
    (p : ℕ) (hp : p ≤ 57593) :
    2 * cnt (carry x) p + ((scan x <<< 1).testBit p).toNat = cnt x p := by
  induction p with
  | zero => simp [cnt]
  | succ p ih =>
    specialize ih (by omega)
    have hb := congrArg (fun a : ℕ => a.testBit p) h
    simp only [Nat.testBit_and, Nat.testBit_xor, low_spec, decide_eq_true (show p < 57593 by omega),
      Bool.and_true, Nat.zero_testBit] at hb
    rw [cnt, cnt, Nat.testBit_shiftLeft, Nat.add_sub_cancel, decide_eq_true (by omega : 1 ≤ p+1), Bool.true_and]
    have hc : (carry x).testBit p = (x.testBit p && (scan x <<< 1).testBit p) := Nat.testBit_and ..
    rw [hc]
    cases he : (scan x).testBit p <;> cases hg : x.testBit p <;>
      cases hf : (scan x <<< 1).testBit p <;> simp [he, hg, hf] at hb ih ⊢ <;> omega

lemma dig_count (k x p : ℕ) (hc : cert k x = 0) (hp : p < 57593) :
    dig k x p = cnt x (p+1) := by
  induction k generalizing x with
  | zero =>
    change x = 0 at hc
    subst x
    have hz : ∀ q, cnt 0 q = 0 := by
      intro q
      induction q <;> simp_all [cnt]
    exact (hz _).symm
  | succ k ih =>
    change ((scan x ^^^ (x ^^^ (scan x <<< 1))) &&& low 57593) ||| cert k (carry x) = 0 at hc
    rw [Nat.or_eq_zero_iff] at hc
    change 2 * dig k (carry x) p + ((scan x).testBit p).toNat = _
    rw [ih _ hc.2]
    have he := carry_count x hc.1 (p+1) hp
    rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel, decide_eq_true (by omega : 1 ≤ p+1), Bool.true_and] at he
    exact he

lemma force_eq (f : ℕ → ℕ) (n : ℕ) : forceArg f n = f n := by
  cases n <;> rfl

lemma bucket_bit (k x b p : ℕ) (hp : p < 57593) :
    (bucket k x b ((b * dig k x p) % 36)).testBit p = true := by
  induction k generalizing x b with
  | zero =>
    change (if (b * 0) % 36 = 0 then low 57593 else 0).testBit p = true
    simp [low_spec, hp]
  | succ k ih =>
    let g := bucket k (carry x) (2*b)
    let v := dig k (carry x) p
    let j := b * (2*v + ((scan x).testBit p).toNat) % 36
    change ((forceArg g j ^^^ (forceArg g j &&& scan x)) |||
      (forceArg g ((j + 36 - b % 36) % 36) &&& scan x)).testBit p = true
    simp only [force_eq, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    have hg : (g (2*b*v % 36)).testBit p = true := ih _ _
    have ht : b * (2*v) = 2*b*v := by ring
    cases e : (scan x).testBit p
    · have hj : j = 2*b*v % 36 := by simp [j, e, ht]
      simp [hj, hg]
    · have hj : (j + 36 - b % 36) % 36 = 2*b*v % 36 := by
        simp only [j, e, Bool.toNat_true, Nat.mul_add, mul_one, ht]
        omega
      simp [hj, hg]

def X (i : ℕ) := (22+i) % 36
def Y (s j : ℕ) := (s+22+j) % 36

lemma dynamics (H : ℕ → ℕ → Prop) [∀ x y, Decidable (H x y)] (s : ℕ)
    (safe : ∀ i j, vacant i j = true → ¬ H (X i) (Y s j))
    (V : ℕ → ℕ → ℕ → ℕ)
    (init : ∀ x < 36, ∀ y < 36, V 0 x y = if H x y then 1 else 0)
    (step : ∀ t < 18, ∀ x < 36, ∀ y < 36,
      V (t+1) x y = if H x y then 2^(t+1) else
        max (V t x y + V t ((x+1) % 36) ((y+1) % 36))
          (V t ((x+1) % 36) y + V t x ((y+1) % 36)))
    (bound : ∀ x < 36, ∀ y < 36, 100*V 18 x y ≥ 99*2^18) : False := by
  have hx (i) : X i < 36 := Nat.mod_lt _ (by omega)
  have hy (j) : Y s j < 36 := Nat.mod_lt _ (by omega)
  have hh (t : ℕ) (ht : t ≤ 18) (i j : ℕ) :
      V t (X i) (Y s j) + loss t i j ≤ 2^t := by
    induction t generalizing i j with
    | zero =>
      rw [init _ (hx i) _ (hy j)]
      change _ + (vacant i j).toNat ≤ 2^0
      cases h : vacant i j
      · simp only [Bool.toNat_false]; split <;> omega
      · rw [ite_eq_right (safe i j h)]
        exact le_rfl
    | succ t ih =>
      have h₀ := ih (by omega) i j
      have h₁ := ih (by omega) (i+1) (j+1)
      have h₂ := ih (by omega) (i+1) j
      have h₃ := ih (by omega) i (j+1)
      have ex : (X i + 1) % 36 = X (i+1) := by unfold X; omega
      have ey : (Y s j + 1) % 36 = Y s (j+1) := by unfold Y; omega
      rw [step _ ht _ (hx i) _ (hy j), ex, ey, pow_succ]
      change _ + (if vacant i j then
        min (loss t i j + loss t (i+1) (j+1)) (loss t (i+1) j + loss t i (j+1)) else 0) ≤ _
      by_cases hv : vacant i j = true
      · rw [ite_eq_left hv, ite_eq_right (safe i j hv)]
        omega
      · rw [ite_eq_right hv]
        split <;> omega
  have h := hh 18 le_rfl 0 0
  rw [loss_val] at h
  have := bound _ (hx 0) _ (hy 0)
  omega

lemma union_zero (n : ℕ) (f : ℕ → ℕ) (h : unionBits n f = 0) (i : ℕ) (hi : i < n) :
    f i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change unionBits n f ||| f n = 0 at h
    rw [Nat.or_eq_zero_iff] at h
    by_cases he : i = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

lemma exclusion (i j p : ℕ) (hv : vacant i j = true)
    (ha : hits.testBit p = true) (hb : back.testBit p = true)
    (hx : cnt hits (p+1) % 36 = 23+i)
    (hy : cnt back (p+1) % 36 = 14-j) : False := by
  simp only [vacant, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hp := ((hits_spec p).mp ha).1
  have h1 := bucket_bit 13 hits 1 p hp
  have h2 := bucket_bit 13 back 1 p hp
  rw [one_mul, dig_count _ _ _ ch hp, hx] at h1
  rw [one_mul, dig_count _ _ _ cb hp, hy] at h2
  have ht := union_zero _ _ (union_zero _ _ clean i hv.1.1) j hv.1.2
  have hz := congrArg (fun x : ℕ => x.testBit p) ht
  simp only [hv.2, ite_true, Nat.testBit_and, ha, hb, h1, h2, Nat.zero_testBit] at hz
  contradiction

section
variable (primes : Finset ℕ)
def rk (p : ℕ) := (primes.filter (fun q => q < p)).card

lemma rank_step (p : ℕ) :
    rk primes (p+1) = rk primes p + if p ∈ primes then 1 else 0 := by
  unfold rk
  split
  next hp =>
    have e : primes.filter (fun q => q < p+1) =
        insert p (primes.filter (fun q => q < p)) := by
      ext q
      simp only [mem_filter, mem_insert]
      by_cases h : q = p
      · subst q
        simp [hp]
      · simp [h, show q < p+1 ↔ q < p by omega]
    rw [e, card_insert_of_notMem (by simp)]
  next hp =>
    have e : primes.filter (fun q => q < p+1) = primes.filter (fun q => q < p) := by
      ext q
      simp only [mem_filter]
      exact and_congr_right fun h => by
        have : q ≠ p := fun hq => hp (hq ▸ h)
        omega
    rw [e, Nat.add_zero]

variable (hs : ∀ p, p ∈ primes ↔ p < 471292 ∧ 5 ≤ p ∧ Nat.Prime p)
include hs
lemma front_rank (p : ℕ) (hp : p ≤ 57593) : cnt hits p = rk primes p := by
  induction p with
  | zero => simp [cnt, rk]
  | succ p ih =>
    rw [cnt, rank_step, ih (by omega)]
    have hm : hits.testBit p = true ↔ p ∈ primes := by
      rw [hits_spec, hs]
      simp only [show p < 57593 by omega, show p < 471292 by omega, true_and]
    by_cases h : p ∈ primes
    · simp [h, hm.mpr h]
    · simp [h, Bool.eq_false_iff.mpr (mt hm.mp h)]

lemma back_mem (p : ℕ) (hp : p < 57593) :
    back.testBit p = true ↔ 471292-p ∈ primes := by
  by_cases hz : p = 0
  · subst p
    have h : back.testBit 0 = false := Eq.refl _
    simp [h, hs]
  rw [back, Nat.testBit_and, Nat.testBit_xor, low_spec, decide_eq_true hp, Bool.true_and,
    Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, comp_spec (by omega), hs, and_iff_right (by omega : 5 ≤ 471292-p), and_iff_right (by omega : 471292-p < 471292)]

lemma back_rank (p : ℕ) (hp : p < 57593) :
    rk primes (471292-p) + cnt back (p+1) = primes.card := by
  induction p with
  | zero =>
    have hz : back.testBit 0 = false := Eq.refl _
    have he : primes.filter (fun q => q < 471292) = primes := by
      exact filter_true_of_mem fun q h => ((hs _).mp h).1
    simp [cnt, hz, rk, he]
  | succ p ih =>
    specialize ih (by omega)
    rw [show 471292-p = 471292-(p+1)+1 by omega, rank_step] at ih
    rw [cnt]
    by_cases h : 471292-(p+1) ∈ primes
    · rw [(back_mem primes hs _ hp).mpr h, Bool.toNat_true]
      rw [ite_eq_left h] at ih
      omega
    · rw [Bool.eq_false_iff.mpr (mt (back_mem primes hs _ hp).mp h), Bool.toNat_false]
      rw [ite_eq_right h] at ih
      omega

lemma small (p : ℕ) (hp : rk primes p < 5832) : p < 57593 := by
  have hc : rk primes 57593 = 5832 :=
    (front_rank primes hs _ le_rfl).symm.trans ((dig_count 13 hits 57592 ch (by omega)).symm.trans cutoff)
  by_contra! h
  have hm : rk primes 57593 ≤ rk primes p := by
    apply card_le_card
    exact fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, lt_of_lt_of_le (mem_filter.mp hq).2 h⟩
  omega

def marked (x y : ℕ) : Prop := ∃ p ∈ primes, rk primes p < 5832 ∧ 471292-p ∈ primes ∧
    rk primes p % 36 = x ∧ rk primes (471292-p) % 36 = y

lemma safe_cells (i j : ℕ) (hv : vacant i j = true) :
    ¬ marked primes (X i) (Y primes.card j) := by
  rintro ⟨p, ha, hr, hb, hx, hy⟩
  have hp := small primes hs _ hr
  have h₀ := (hs p).mp ha
  have ht := (hits_spec p).mpr ⟨hp, h₀.2⟩
  apply exclusion i j p hv ht ((back_mem primes hs p hp).mpr hb)
  · rw [cnt, ht, Bool.toNat_true, front_rank primes hs p hp.le]
    unfold X at hx
    have hi : i < 8 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1
    omega
  · have he := back_rank primes hs p hp
    unfold Y at hy
    have hj : j < 12 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2
    omega

end
end Coupled
open Coupled

theorem Conjectures.Cuts.Refute8ade44a667128f543fa6dc3c : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let m := 2*k
      let r := fun p : ℕ => (P.filter (fun q => q<p)).card
      let H := fun x y : ℕ => ∃ p ∈ P, r p < k^3 ∧ n-p ∈ P ∧
        r p % m=x ∧ r (n-p) % m=y
      ∃ V : ℕ → ℕ → ℕ → ℕ,
        (∀ x < m, ∀ y < m, V 0 x y = if H x y then 1 else 0) ∧
        (∀ i < k, ∀ x < m, ∀ y < m,
          let a := (x+1) % m
          let b := (y+1) % m
          V (i+1) x y = if H x y then 2^(i+1) else
            max (V i x y + V i a b) (V i a y + V i x b)) ∧
        ∀ x < m, ∀ y < m, 100*V k x y ≥ 99*2^k) := by
  classical
  intro h
  have he := h 471292 (by omega) ⟨235646, rfl⟩
  have hl : Nat.log 2 471292 = 18 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  rw [hl] at he
  let s := (Finset.range 471292).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
  have hs : ∀ p, p ∈ s ↔ p < 471292 ∧ 5 ≤ p ∧ Nat.Prime p := by
    intro p
    rw [Finset.mem_filter, Finset.mem_range]
  obtain ⟨V, init, step, bound⟩ := he
  exact dynamics (fun x y => ∃ p ∈ s, rk s p < 5832 ∧ 471292-p ∈ s ∧ rk s p % 36 = x ∧ rk s (471292-p) % 36 = y) s.card (safe_cells s hs) V init step bound
