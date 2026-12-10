import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.DefsMantissa
open scoped BigOperators

namespace TA31D

universe u

abbrev cutoff : ℕ := 562
abbrev upper : ℕ := 100008984576
abbrev pairMax : ℕ := 177635851
abbrev tripleMax : ℕ := 315516
abbrev smallCap : ℕ := 2400
abbrev blockLen : ℕ := 1048576
abbrev nBlk : ℕ := 31792
abbrev postStart : ℕ := 3176
abbrev unifStart : ℕ := 16
def logScale : ℕ := 2 ^ 48
def logMantissa : ℕ := 8192
abbrev logFudge : ℕ := 4194304

def brk {α : Sort u} (x : α) : α := x

noncomputable def forceNat {α : Sort u} (x : ℕ) (k : ℕ → α) : α :=
  Bool.rec (brk (k x)) (brk (k 0)) (Nat.beq x 0)

theorem forceNat_eq {α : Sort u} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  unfold forceNat
  cases x <;> rfl

/-! ### Class metadata for 12 odd primes p in 53..103 (924 coprime classes) -/

def clsQ (c : ℕ) : ℕ :=
  if c < 52 then 53 else if c < 110 then 59 else if c < 170 then 61 else if c < 236 then 67
  else if c < 306 then 71 else if c < 378 then 73 else if c < 456 then 79 else if c < 538 then 83
  else if c < 626 then 89 else if c < 722 then 97 else if c < 822 then 101 else 103

def clsPhi (c : ℕ) : ℕ :=
  if c < 52 then 52 else if c < 110 then 58 else if c < 170 then 60 else if c < 236 then 66
  else if c < 306 then 70 else if c < 378 then 72 else if c < 456 then 78 else if c < 538 then 82
  else if c < 626 then 88 else if c < 722 then 96 else if c < 822 then 100 else 102

def clsBase (c : ℕ) : ℕ :=
  if c < 52 then 0 else if c < 110 then 52 else if c < 170 then 110 else if c < 236 then 170
  else if c < 306 then 236 else if c < 378 then 306 else if c < 456 then 378
  else if c < 538 then 456 else if c < 626 then 538 else if c < 722 then 626
  else if c < 822 then 722 else 822

def clsAPacked : ℕ := 0xcd97263c58705fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030407263c58705fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040705fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030406c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030406951a13e74d992e549911e345890e14180fdf3d78edd3970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c1019d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c1420304064478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030406345890e14180fdf3d78edd3970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030405e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030405d3970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10168cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101

def clsA (c : ℕ) : ℕ := Nat.land (Nat.shiftRight clsAPacked (Nat.mul 7 c)) 127

def clsW (_c : ℕ) : ℕ := 2097152

def clsFirst (_c : ℕ) : ℕ := 1589

def clsLast (_c : ℕ) : ℕ := 15895

def clsBand (c : ℕ) : ℕ :=
  if c < 52 then 52480 else if c < 110 then 47872 else if c < 170 then 47104
  else if c < 236 then 43520 else if c < 306 then 43008 else if c < 378 then 41216
  else if c < 456 then 38400 else if c < 538 then 37120 else if c < 626 then 35072
  else if c < 722 then 33536 else if c < 822 then 31744 else 32256

def clsShSeg (_c : ℕ) : ℕ := 7

def clsStep (c : ℕ) : ℕ := 3 * clsW c

def qBase (q : ℕ) : ℕ :=
  if q = 53 then 0 else if q = 59 then 52 else if q = 61 then 110 else if q = 67 then 170
  else if q = 71 then 236 else if q = 73 then 306 else if q = 79 then 378 else if q = 83 then 456
  else if q = 89 then 538 else if q = 97 then 626 else if q = 101 then 722 else 822

/-! ### Linnik k = 1, 2, 3 decomposition for n <= upper with cutoff = 562 -/

noncomputable def roughWeight (n : ℕ) : ℝ :=
  if cutoff < n.minFac then Real.log (n : ℝ) else 0

noncomputable def smallWeight (n : ℕ) : ℝ :=
  if n.minFac ≤ cutoff then ArithmeticFunction.vonMangoldt n else 0

def residuePrefix (q n a : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => k % q = a

def pairDivs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun u =>
    cutoff < u.1.minFac ∧ cutoff < u.2.minFac ∧ u.1 * u.2 = n

def tripDivs (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).filter fun u =>
    cutoff < u.1.minFac ∧ cutoff < u.2.1.minFac ∧ cutoff < u.2.2.minFac ∧
      u.1 * u.2.1 * u.2.2 = n

def roughPairs (q n a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun u =>
    cutoff < u.1.minFac ∧ cutoff < u.2.minFac ∧ u.1 * u.2 ≤ n ∧ (u.1 * u.2) % q = a

def roughTriples (q n a : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter fun u =>
    cutoff < u.1.minFac ∧ cutoff < u.2.1.minFac ∧ cutoff < u.2.2.minFac ∧
      u.1 * u.2.1 * u.2.2 ≤ n ∧ (u.1 * u.2.1 * u.2.2) % q = a

theorem rough_ge_563 {m : ℕ} (hm : cutoff < m.minFac) : 563 ≤ m := by
  have hm0 : m ≠ 0 := by rintro rfl; norm_num [cutoff] at hm
  have hm1 : m ≠ 1 := by rintro rfl; norm_num [cutoff] at hm
  have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
  change 562 < m.minFac at hm
  omega

theorem rough_of_dvd {m n : ℕ} (hn : cutoff < n.minFac) (h1 : 1 < m) (hd : m ∣ n) :
    cutoff < m.minFac := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd2 : m.minFac ∣ n := (Nat.minFac_dvd m).trans hd
  have hle : n.minFac ≤ m.minFac := Nat.minFac_le_of_dvd hp.two_le hd2
  omega

theorem rough_mul_minFac {u v : ℕ} (hu : cutoff < u.minFac) (hv : cutoff < v.minFac) :
    cutoff < (u * v).minFac := by
  have hu5 : 563 ≤ u := rough_ge_563 hu
  have hv5 : 563 ≤ v := rough_ge_563 hv
  have hp : (u * v).minFac.Prime := Nat.minFac_prime (by nlinarith)
  have hd : (u * v).minFac ∣ u * v := Nat.minFac_dvd (u * v)
  rcases hp.dvd_mul.mp hd with h | h
  · exact lt_of_lt_of_le hu (Nat.minFac_le_of_dvd hp.two_le h)
  · exact lt_of_lt_of_le hv (Nat.minFac_le_of_dvd hp.two_le h)

theorem prime_of_rough_lt_sq {m : ℕ} (hm : cutoff < m.minFac) (hlt : m < 563 * 563) :
    m.Prime := by
  have hm5 : 563 ≤ m := rough_ge_563 hm
  by_contra hcomp
  have hs := Nat.minFac_sq_le_self (by omega) hcomp
  change 562 < m.minFac at hm
  nlinarith

theorem pairDivs_of_small {n : ℕ} (hs : n.minFac ≤ cutoff) : pairDivs n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ⟨u, v⟩ h
  simp only [pairDivs, Finset.mem_filter] at h
  have := rough_mul_minFac h.2.1 h.2.2.1
  rw [h.2.2.2] at this
  omega

theorem tripDivs_of_small {n : ℕ} (hs : n.minFac ≤ cutoff) : tripDivs n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ⟨u, v, w⟩ h
  simp only [tripDivs, Finset.mem_filter] at h
  have h1 := rough_mul_minFac h.2.1 h.2.2.1
  have h2 := rough_mul_minFac h1 h.2.2.2.1
  rw [h.2.2.2.2] at h2
  omega

theorem mem_pairDivs {n u v : ℕ} :
    (u, v) ∈ pairDivs n ↔ cutoff < u.minFac ∧ cutoff < v.minFac ∧ u * v = n := by
  simp only [pairDivs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  constructor
  · exact And.right
  · rintro ⟨hu, hv, he⟩
    have hu5 := rough_ge_563 hu
    have hv5 := rough_ge_563 hv
    have hn0 : n ≠ 0 := by rw [← he]; positivity
    exact ⟨⟨⟨⟨v, he.symm⟩, hn0⟩, ⟨⟨u, by rw [mul_comm, he]⟩, hn0⟩⟩, hu, hv, he⟩

theorem mem_tripDivs {n u v w : ℕ} :
    (u, v, w) ∈ tripDivs n ↔
      cutoff < u.minFac ∧ cutoff < v.minFac ∧ cutoff < w.minFac ∧ u * v * w = n := by
  simp only [tripDivs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  constructor
  · exact And.right
  · rintro ⟨hu, hv, hw, he⟩
    have hu5 := rough_ge_563 hu
    have hv5 := rough_ge_563 hv
    have hw5 := rough_ge_563 hw
    have hn0 : n ≠ 0 := by rw [← he]; positivity
    refine ⟨⟨⟨⟨v * w, by rw [← mul_assoc, he]⟩, hn0⟩,
      ⟨⟨u * w, by rw [← he]; ring⟩, hn0⟩,
      ⟨⟨u * v, by rw [mul_comm, he]⟩, hn0⟩⟩, hu, hv, hw, he⟩

theorem prime_minFac_gt {p : ℕ} (hp : p.Prime) (h5 : 563 ≤ p) : cutoff < p.minFac := by
  rw [hp.minFac_eq]; change 562 < p; omega

theorem pairDivs_prime {p : ℕ} (hp : p.Prime) : pairDivs p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ⟨u, v⟩ h
  obtain ⟨hu, hv, he⟩ := mem_pairDivs.mp h
  have hu5 := rough_ge_563 hu
  have hv5 := rough_ge_563 hv
  rcases (Nat.dvd_prime hp).mp ⟨v, he.symm⟩ with h1 | h1
  · omega
  · subst h1
    have : v = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using he)
    omega

theorem tripDivs_prime {p : ℕ} (hp : p.Prime) : tripDivs p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ⟨u, v, w⟩ h
  obtain ⟨hu, hv, hw, he⟩ := mem_tripDivs.mp h
  have hu5 := rough_ge_563 hu
  have hv5 := rough_ge_563 hv
  have hw5 := rough_ge_563 hw
  rcases (Nat.dvd_prime hp).mp ⟨v * w, by rw [← mul_assoc, he]⟩ with h1 | h1
  · omega
  · subst h1
    have : v * w = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [mul_assoc] using he)
    nlinarith

theorem mul_prime_dvd_cases {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hu : 1 < u) (hv : 1 < v) (he : u * v = p * q) :
    (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  have hdp : p ∣ u * v := ⟨q, he⟩
  rcases hp.dvd_mul.mp hdp with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hqeq : k * v = q := Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith)
    rcases (Nat.dvd_prime hq).mp ⟨k, by rw [mul_comm, hqeq]⟩ with hv1 | hvq
    · omega
    · subst hvq
      have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by simpa using hqeq)
      left; exact ⟨by rw [hk, hk1, mul_one], rfl⟩
  · have hqeq : u * k = q := Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith)
    rcases (Nat.dvd_prime hq).mp ⟨k, hqeq.symm⟩ with hu1 | huq
    · omega
    · subst huq
      have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using hqeq)
      right; exact ⟨rfl, by rw [hk, hk1, mul_one]⟩

theorem tripDivs_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    tripDivs (p * q) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ⟨u, v, w⟩ h
  obtain ⟨hu, hv, hw, he⟩ := mem_tripDivs.mp h
  have hu5 := rough_ge_563 hu
  have hv5 := rough_ge_563 hv
  have hw5 := rough_ge_563 hw
  have h1 : (u * v) * w = p * q := he
  rcases mul_prime_dvd_cases hp hq (by nlinarith) (by omega) h1 with ⟨huv, _⟩ | ⟨huv, _⟩
  · rcases (Nat.dvd_prime hp).mp ⟨v, huv.symm⟩ with h2 | h2
    · omega
    · subst h2; have : v = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using huv); omega
  · rcases (Nat.dvd_prime hq).mp ⟨v, huv.symm⟩ with h2 | h2
    · omega
    · subst h2; have : v = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using huv); omega

theorem mul_three_primes_pair {p q r u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hu : 1 < u) (hv : 1 < v) (he : u * v = p * q * r) :
    (u = p ∧ v = q * r) ∨ (u = q ∧ v = p * r) ∨ (u = r ∧ v = p * q) ∨
    (u = q * r ∧ v = p) ∨ (u = p * r ∧ v = q) ∨ (u = p * q ∧ v = r) := by
  have hdp : p ∣ u * v := ⟨q * r, by rw [he]; ring⟩
  rcases hp.dvd_mul.mp hdp with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hrem : k * v = q * r := Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith)
    by_cases hk1 : k = 1
    · left; refine ⟨by rw [hk, hk1, mul_one], by rw [hk1, one_mul] at hrem; exact hrem⟩
    · have hkgt : 1 < k := by
        have : k ≠ 0 := by intro h0; rw [h0, zero_mul] at hrem; exact Nat.mul_ne_zero hq.ne_zero hr.ne_zero hrem.symm
        omega
      rcases mul_prime_dvd_cases hq hr hkgt hv hrem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; right; right; right; exact ⟨by rw [hk, h1], h2⟩
      · right; right; right; right; left; exact ⟨by rw [hk, h1], h2⟩
  · have hrem : u * k = q * r := Nat.eq_of_mul_eq_mul_left hp.pos (by nlinarith)
    by_cases hk1 : k = 1
    · right; right; right; left; refine ⟨by rw [hk1, mul_one] at hrem; exact hrem, by rw [hk, hk1, mul_one]⟩
    · have hkgt : 1 < k := by
        have : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hrem; exact Nat.mul_ne_zero hq.ne_zero hr.ne_zero hrem.symm
        omega
      rcases mul_prime_dvd_cases hq hr hu hkgt hrem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; exact ⟨h1, by rw [hk, h2]⟩
      · right; right; left; exact ⟨h1, by rw [hk, h2]⟩

theorem mul_three_primes_trip {p q r u v w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hu : 1 < u) (hv : 1 < v) (hw : 1 < w) (he : u * v * w = p * q * r) :
    (u = p ∧ v = q ∧ w = r) ∨ (u = p ∧ v = r ∧ w = q) ∨
    (u = q ∧ v = p ∧ w = r) ∨ (u = q ∧ v = r ∧ w = p) ∨
    (u = r ∧ v = p ∧ w = q) ∨ (u = r ∧ v = q ∧ w = p) := by
  have he' : u * (v * w) = p * q * r := by rw [← mul_assoc]; exact he
  rcases mul_three_primes_pair hp hq hr hu (by nlinarith) he' with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases mul_prime_dvd_cases hq hr hv hw h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨h1, a, b⟩
    · exact Or.inr (Or.inl ⟨h1, a, b⟩)
  · rcases mul_prime_dvd_cases hp hr hv hw h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, a, b⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, a, b⟩)))
  · rcases mul_prime_dvd_cases hp hq hv hw h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, a, b⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, a, b⟩))))
  · rcases (Nat.dvd_prime hp).mp ⟨w, h2.symm⟩ with h | h
    · omega
    · subst h; have : w = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h2); omega
  · rcases (Nat.dvd_prime hq).mp ⟨w, h2.symm⟩ with h | h
    · omega
    · subst h; have : w = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using h2); omega
  · rcases (Nat.dvd_prime hr).mp ⟨w, h2.symm⟩ with h | h
    · omega
    · subst h; have : w = 1 := Nat.eq_of_mul_eq_mul_left hr.pos (by simpa using h2); omega

theorem not_isPrimePow_mul_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ IsPrimePow (p * q) := by
  intro ⟨r, k, hr, hk, heq⟩
  have hrp : r.Prime := Nat.prime_iff.mpr hr
  have hpr : p ∣ r ^ k := ⟨q, heq⟩
  have hqr : q ∣ r ^ k := ⟨p, by rw [mul_comm, heq]⟩
  have e1 : p = r := (Nat.dvd_prime hrp).mp (hp.dvd_of_dvd_pow hpr) |>.resolve_left hp.ne_one
  have e2 : q = r := (Nat.dvd_prime hrp).mp (hq.dvd_of_dvd_pow hqr) |>.resolve_left hq.ne_one
  exact hne (e1.trans e2.symm)

theorem not_isPrimePow_mul3 {p q r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : p ≠ r) : ¬ IsPrimePow (p * q * r) := by
  intro ⟨s, k, hs, hk, heq⟩
  have hsp : s.Prime := Nat.prime_iff.mpr hs
  have hps : p ∣ s ^ k := ⟨q * r, by rw [← mul_assoc]; exact heq⟩
  have hrs : r ∣ s ^ k := ⟨p * q, by rw [mul_comm]; exact heq⟩
  have e1 : p = s := (Nat.dvd_prime hsp).mp (hp.dvd_of_dvd_pow hps) |>.resolve_left hp.ne_one
  have e2 : r = s := (Nat.dvd_prime hsp).mp (hr.dvd_of_dvd_pow hrs) |>.resolve_left hr.ne_one
  exact hne (e1.trans e2.symm)

theorem linnik_one {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.vonMangoldt p =
      Real.log (p : ℝ) -
      ((pairDivs p).card : ℝ) * Real.log (p : ℝ) / 2 +
      ((tripDivs p).card : ℝ) * Real.log (p : ℝ) / 3 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, pairDivs_prime hp, tripDivs_prime hp]
  simp

theorem linnik_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 563 ≤ p) (hq5 : 563 ≤ q) :
    ArithmeticFunction.vonMangoldt (p * q) =
      Real.log ((p * q : ℕ) : ℝ) -
      ((pairDivs (p * q)).card : ℝ) * Real.log ((p * q : ℕ) : ℝ) / 2 +
      ((tripDivs (p * q)).card : ℝ) * Real.log ((p * q : ℕ) : ℝ) / 3 := by
  rw [tripDivs_two_primes hp hq]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_div, add_zero]
  by_cases heq : p = q
  · subst heq
    have hcard : pairDivs (p * p) = {(p, p)} := by
      ext ⟨u, v⟩
      rw [mem_pairDivs, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hv, he⟩
        have := mul_prime_dvd_cases hp hp (by have := rough_ge_563 hu; omega) (by have := rough_ge_563 hv; omega) he
        rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> exact Prod.ext a b
      · rintro h; cases h; exact ⟨prime_minFac_gt hp hp5, prime_minFac_gt hp hp5, rfl⟩
    rw [hcard, Finset.card_singleton, Nat.cast_one, one_mul]
    have hsq : p * p = p ^ 2 := (sq p).symm
    rw [hsq, ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  · have hcard : pairDivs (p * q) = {(p, q), (q, p)} := by
      ext ⟨u, v⟩
      rw [mem_pairDivs, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hv, he⟩
        rcases mul_prime_dvd_cases hp hq (by have := rough_ge_563 hu; omega) (by have := rough_ge_563 hv; omega) he
          with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl (Prod.ext a b)
        · exact Or.inr (Prod.ext a b)
      · rintro (h | h) <;> cases h
        · exact ⟨prime_minFac_gt hp hp5, prime_minFac_gt hq hq5, rfl⟩
        · exact ⟨prime_minFac_gt hq hq5, prime_minFac_gt hp hp5, mul_comm q p⟩
    have hne_pair : (p, q) ≠ (q, p) := fun h => heq (Prod.mk.inj h).1
    rw [hcard, Finset.card_pair hne_pair,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (not_isPrimePow_mul_ne hp hq heq)]
    push_cast; ring

set_option maxHeartbeats 1200000 in
theorem linnik_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hrp : r.Prime)
    (hp5 : 563 ≤ p) (hq5 : 563 ≤ q) (hr5 : 563 ≤ r) (hpq : p ≤ q) (hqr : q ≤ r) :
    ArithmeticFunction.vonMangoldt (p * q * r) =
      Real.log ((p * q * r : ℕ) : ℝ) -
      ((pairDivs (p * q * r)).card : ℝ) * Real.log ((p * q * r : ℕ) : ℝ) / 2 +
      ((tripDivs (p * q * r)).card : ℝ) * Real.log ((p * q * r : ℕ) : ℝ) / 3 := by
  have hpR := prime_minFac_gt hp hp5
  have hqR := prime_minFac_gt hq hq5
  have hrR := prime_minFac_gt hrp hr5
  by_cases epq : p = q
  · subst epq
    by_cases eqr : p = r
    · subst eqr
      have hpc : pairDivs (p * p * p) = {(p, p * p), (p * p, p)} := by
        ext ⟨u, v⟩
        rw [mem_pairDivs, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hv, he⟩
          rcases mul_three_primes_pair hp hp hp (by have := rough_ge_563 hu; omega) (by have := rough_ge_563 hv; omega) he
            with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl (Prod.ext a b)
          · exact Or.inl (Prod.ext a b)
          · exact Or.inl (Prod.ext a b)
          · exact Or.inr (Prod.ext a b)
          · exact Or.inr (Prod.ext a b)
          · exact Or.inr (Prod.ext a b)
        · rintro (h | h) <;> cases h
          · exact ⟨hpR, rough_mul_minFac hpR hpR, by ring⟩
          · exact ⟨rough_mul_minFac hpR hpR, hpR, rfl⟩
      have htc : tripDivs (p * p * p) = {(p, p, p)} := by
        ext ⟨u, v, w⟩
        rw [mem_tripDivs, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hv, hw, he⟩
          rcases mul_three_primes_trip hp hp hp (by have := rough_ge_563 hu; omega)
            (by have := rough_ge_563 hv; omega) (by have := rough_ge_563 hw; omega) he
            with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
            exact Prod.ext a (Prod.ext b c)
        · rintro h; cases h; exact ⟨hpR, hpR, hpR, rfl⟩
      have hne1 : (p, p * p) ≠ (p * p, p) := fun h => by
        have := (Prod.mk.inj h).1; nlinarith
      rw [hpc, Finset.card_pair hne1, htc, Finset.card_singleton]
      have hcb : p * p * p = p ^ 3 := by ring
      rw [hcb, ArithmeticFunction.vonMangoldt_apply_pow (by decide : 3 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
      push_cast; ring
    · have hpc : pairDivs (p * p * r) = {(p, p * r), (p * r, p), (p * p, r), (r, p * p)} := by
        ext ⟨u, v⟩
        rw [mem_pairDivs]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, he⟩
          rcases mul_three_primes_pair hp hp hrp (by have := rough_ge_563 hu; omega) (by have := rough_ge_563 hv; omega) he
            with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
          · exact Or.inr (Or.inl ⟨a, b⟩)
          · exact Or.inr (Or.inl ⟨a, b⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hpR, rough_mul_minFac hpR hrR, by ring⟩
          · exact ⟨rough_mul_minFac hpR hrR, hpR, by ring⟩
          · exact ⟨rough_mul_minFac hpR hpR, hrR, rfl⟩
          · exact ⟨hrR, rough_mul_minFac hpR hpR, by ring⟩
      have htc : tripDivs (p * p * r) = {(p, p, r), (p, r, p), (r, p, p)} := by
        ext ⟨u, v, w⟩
        rw [mem_tripDivs]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, hw, he⟩
          rcases mul_three_primes_trip hp hp hrp (by have := rough_ge_563 hu; omega)
            (by have := rough_ge_563 hv; omega) (by have := rough_ge_563 hw; omega) he
            with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
          · exact Or.inl ⟨a, b, c⟩
          · exact Or.inr (Or.inl ⟨a, b, c⟩)
          · exact Or.inl ⟨a, b, c⟩
          · exact Or.inr (Or.inl ⟨a, b, c⟩)
          · exact Or.inr (Or.inr ⟨a, b, c⟩)
          · exact Or.inr (Or.inr ⟨a, b, c⟩)
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨hpR, hpR, hrR, rfl⟩
          · exact ⟨hpR, hrR, hpR, by ring⟩
          · exact ⟨hrR, hpR, hpR, by ring⟩
      have hpcard : (pairDivs (p * p * r)).card = 4 := by
        rw [hpc]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq]; intro h
          rcases (Nat.dvd_prime hrp).mp ⟨p, h.1.symm⟩ with h1 | h1 <;> omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h)
          · exact eqr (Nat.eq_of_mul_eq_mul_left hp.pos h.1).symm
          · nlinarith [h.1]
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h)
          · nlinarith [h.1]
          · nlinarith [h.1]
          · exact eqr h.1
      have htcard : (tripDivs (p * p * r)).card = 3 := by
        rw [htc]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq]; intro h; exact eqr h.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h)
          · exact eqr h.2.1
          · exact eqr h.1
      rw [hpcard, htcard,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (not_isPrimePow_mul3 hp hrp eqr)]
      push_cast; ring
  · by_cases eqr : q = r
    · subst eqr
      have hpc : pairDivs (p * q * q) = {(p, q * q), (q * q, p), (q, p * q), (p * q, q)} := by
        ext ⟨u, v⟩
        rw [mem_pairDivs]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, he⟩
          rcases mul_three_primes_pair hp hq hq (by have := rough_ge_563 hu; omega) (by have := rough_ge_563 hv; omega) he
            with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
          · exact Or.inr (Or.inl ⟨a, b⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hpR, rough_mul_minFac hqR hqR, by ring⟩
          · exact ⟨rough_mul_minFac hqR hqR, hpR, by ring⟩
          · exact ⟨hqR, rough_mul_minFac hpR hqR, by ring⟩
          · exact ⟨rough_mul_minFac hpR hqR, hqR, rfl⟩
      have htc : tripDivs (p * q * q) = {(p, q, q), (q, p, q), (q, q, p)} := by
        ext ⟨u, v, w⟩
        rw [mem_tripDivs]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, hw, he⟩
          rcases mul_three_primes_trip hp hq hq (by have := rough_ge_563 hu; omega)
            (by have := rough_ge_563 hv; omega) (by have := rough_ge_563 hw; omega) he
            with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
          · exact Or.inl ⟨a, b, c⟩
          · exact Or.inl ⟨a, b, c⟩
          · exact Or.inr (Or.inl ⟨a, b, c⟩)
          · exact Or.inr (Or.inr ⟨a, b, c⟩)
          · exact Or.inr (Or.inl ⟨a, b, c⟩)
          · exact Or.inr (Or.inr ⟨a, b, c⟩)
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨hpR, hqR, hqR, rfl⟩
          · exact ⟨hqR, hpR, hqR, by ring⟩
          · exact ⟨hqR, hqR, hpR, by ring⟩
      have hpcard : (pairDivs (p * q * q)).card = 4 := by
        rw [hpc]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq]; intro h; nlinarith [h.1]
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h)
          · nlinarith [h.1]
          · exact epq (Nat.eq_of_mul_eq_mul_right hq.pos h.1).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h)
          · nlinarith [h.1]
          · exact epq h.1
          · nlinarith [h.1]
      have htcard : (tripDivs (p * q * q)).card = 3 := by
        rw [htc]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq]; intro h; exact epq h.2.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h) <;> exact epq h.1
      rw [hpcard, htcard,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (not_isPrimePow_mul3 hp hq epq)]
      push_cast; ring
    · have epr : p ≠ r := by omega
      have hpc : pairDivs (p * q * r) =
          {(p, q * r), (q, p * r), (r, p * q), (q * r, p), (p * r, q), (p * q, r)} := by
        ext ⟨u, v⟩
        rw [mem_pairDivs]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, he⟩
          exact mul_three_primes_pair hp hq hrp (by have := rough_ge_563 hu; omega) (by have := rough_ge_563 hv; omega) he
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hpR, rough_mul_minFac hqR hrR, by ring⟩
          · exact ⟨hqR, rough_mul_minFac hpR hrR, by ring⟩
          · exact ⟨hrR, rough_mul_minFac hpR hqR, by ring⟩
          · exact ⟨rough_mul_minFac hqR hrR, hpR, by ring⟩
          · exact ⟨rough_mul_minFac hpR hrR, hqR, by ring⟩
          · exact ⟨rough_mul_minFac hpR hqR, hrR, rfl⟩
      have htc : tripDivs (p * q * r) =
          {(p, q, r), (p, r, q), (q, p, r), (q, r, p), (r, p, q), (r, q, p)} := by
        ext ⟨u, v, w⟩
        rw [mem_tripDivs]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hv, hw, he⟩
          exact mul_three_primes_trip hp hq hrp (by have := rough_ge_563 hu; omega)
            (by have := rough_ge_563 hv; omega) (by have := rough_ge_563 hw; omega) he
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨hpR, hqR, hrR, rfl⟩
          · exact ⟨hpR, hrR, hqR, by ring⟩
          · exact ⟨hqR, hpR, hrR, by ring⟩
          · exact ⟨hqR, hrR, hpR, by ring⟩
          · exact ⟨hrR, hpR, hqR, by ring⟩
          · exact ⟨hrR, hqR, hpR, by ring⟩
      have hpcard : (pairDivs (p * q * r)).card = 6 := by
        rw [hpc]
        repeat rw [Finset.card_insert_of_notMem]
        · rw [Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq]; intro h; exact eqr h.2
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h)
          · exact epq h.2
          · exact epr h.2
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h)
          · nlinarith [h.2]
          · nlinarith [h.2]
          · rcases (Nat.dvd_prime hrp).mp ⟨q, h.1⟩ with h1 | h1
            · omega
            · nlinarith [h.1]
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h | h)
          · exact eqr h.1
          · nlinarith [h.2]
          · nlinarith [h.2]
          · nlinarith [h.2]
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h | h | h)
          · exact epq h.1
          · exact epr h.1
          · nlinarith [h.2]
          · nlinarith [h.2]
          · nlinarith [h.2]
      have htcard : (tripDivs (p * q * r)).card = 6 := by
        rw [htc]
        repeat rw [Finset.card_insert_of_notMem]
        · rw [Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq]; intro h; exact epq h.2.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h) <;> exact eqr h.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h)
          · exact epr h.2.1
          · exact eqr h.1
          · exact eqr h.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h | h)
          · exact epq h.1
          · exact epq h.1
          · exact epr h.1
          · exact epr h.1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rintro (h | h | h | h | h)
          · exact eqr h.2.1
          · exact epq h.1
          · exact epq h.1
          · exact epr h.1
          · exact epr h.1
      rw [hpcard, htcard,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (not_isPrimePow_mul3 hp hrp epr)]
      push_cast; ring

theorem mangoldtDecomposition (n : ℕ) (hn : n ≤ upper) :
    ArithmeticFunction.vonMangoldt n =
      roughWeight n -
      ((pairDivs n).card : ℝ) * Real.log (n : ℝ) / 2 +
      ((tripDivs n).card : ℝ) * Real.log (n : ℝ) / 3 +
      smallWeight n := by
  by_cases hs : n.minFac ≤ cutoff
  · simp [roughWeight, smallWeight, hs, not_lt.mpr hs, pairDivs_of_small hs, tripDivs_of_small hs]
  have hr : cutoff < n.minFac := by omega
  have hn5 : 563 ≤ n := rough_ge_563 hr
  have hrw : roughWeight n = Real.log (n : ℝ) := ite_eq_left hr
  have hsw : smallWeight n = 0 := ite_eq_right hs
  rw [hrw, hsw, add_zero]
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp5 : 563 ≤ p := by change 562 < n.minFac at hr; exact hr
  have hpn : p ∣ n := Nat.minFac_dvd n
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpn
  by_cases hm1 : m = 1
  · have hnp : n = p := by rw [← hpm, hm1, mul_one]
    rw [hnp]; exact linnik_one hp
  have hm_ne0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hpm; linarith
  have hm_gt1 : 1 < m := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hm_ne0) (Ne.symm hm1)
  have hmr : cutoff < m.minFac := rough_of_dvd hr hm_gt1 ⟨p, by rw [mul_comm, hpm]⟩
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq5 : 563 ≤ q := by change 562 < m.minFac at hmr; exact hmr
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqm.trans ⟨p, by rw [mul_comm, hpm]⟩)
  let r := m / q
  have hqr_eq : q * r = m := Nat.mul_div_cancel' hqm
  have hn3 : p * q * r = n := by rw [mul_assoc, hqr_eq, hpm]
  by_cases hr1 : r = 1
  · have hnpq : n = p * q := by rw [← hn3, hr1, mul_one]
    rw [hnpq]; exact linnik_two hp hq hp5 hq5
  have hr_ne0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hn3; linarith
  have hr_gt1 : 1 < r := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hr_ne0) (Ne.symm hr1)
  have hrr : cutoff < r.minFac := rough_of_dvd hr hr_gt1 ⟨p * q, by rw [mul_comm, hn3]⟩
  have hr_lt : r < 563 * 563 := by
    have hle : p * q * r ≤ upper := hn3.le.trans hn
    have hpq5 : 563 * 563 ≤ p * q := Nat.mul_le_mul hp5 hq5
    by_contra hge
    have hge' : 563 * 563 ≤ r := by omega
    have hbig : 563 * 563 * (563 * 563) ≤ p * q * r := Nat.mul_le_mul hpq5 hge'
    norm_num [upper] at hle hbig
    omega
  have hrp : r.Prime := prime_of_rough_lt_sq hrr hr_lt
  have hr5 : 563 ≤ r := rough_ge_563 hrr
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hrp.two_le ⟨q, by rw [mul_comm, hqr_eq]⟩
  rw [← hn3]
  exact linnik_three hp hq hrp hp5 hq5 hr5 hpq hqr

theorem mem_residuePrefix {q m n a : ℕ} :
    m ∈ residuePrefix q n a ↔ m ≤ n ∧ m % q = a := by
  simp [residuePrefix]

theorem mem_roughPairs {q u v n a : ℕ} :
    (u, v) ∈ roughPairs q n a ↔
      cutoff < u.minFac ∧ cutoff < v.minFac ∧ u * v ≤ n ∧ (u * v) % q = a := by
  simp only [roughPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · have hv := rough_ge_563 h.2.1; exact (Nat.le_mul_of_pos_right u (by omega)).trans h.2.2.1
  · have hu := rough_ge_563 h.1; exact (Nat.le_mul_of_pos_left v (by omega)).trans h.2.2.1

theorem mem_roughTriples {q u v w n a : ℕ} :
    (u, v, w) ∈ roughTriples q n a ↔
      cutoff < u.minFac ∧ cutoff < v.minFac ∧ cutoff < w.minFac ∧
        u * v * w ≤ n ∧ (u * v * w) % q = a := by
  simp only [roughTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_, ?_⟩, h⟩⟩
  · have hv := rough_ge_563 h.2.1; have hw := rough_ge_563 h.2.2.1
    calc u ≤ u * v := Nat.le_mul_of_pos_right u (by omega)
      _ ≤ u * v * w := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ n := h.2.2.2.1
  · have hu := rough_ge_563 h.1; have hw := rough_ge_563 h.2.2.1
    calc v ≤ u * v := Nat.le_mul_of_pos_left v (by omega)
      _ ≤ u * v * w := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ n := h.2.2.2.1
  · have hu := rough_ge_563 h.1; have hv := rough_ge_563 h.2.1
    exact (Nat.le_mul_of_pos_left w (by nlinarith)).trans h.2.2.2.1

theorem sum_pairDivs_eq (q n a : ℕ) :
    (∑ m ∈ residuePrefix q n a, ((pairDivs m).card : ℝ) * Real.log (m : ℝ)) =
      ∑ u ∈ roughPairs q n a, Real.log ((u.1 : ℝ) * (u.2 : ℝ)) := by
  classical
  have h1 : (∑ m ∈ residuePrefix q n a, ((pairDivs m).card : ℝ) * Real.log (m : ℝ)) =
      ∑ m ∈ residuePrefix q n a, ∑ _u ∈ pairDivs m, Real.log (m : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ => s.2) (fun u _ => ⟨u.1 * u.2, u⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, u⟩ h
    obtain ⟨hm, hu⟩ := Finset.mem_sigma.mp h
    obtain ⟨hmn, hma⟩ := mem_residuePrefix.mp hm
    obtain ⟨hu1, hu2, he⟩ := mem_pairDivs.mp hu
    exact mem_roughPairs.mpr ⟨hu1, hu2, he ▸ hmn, he ▸ hma⟩
  · intro ⟨u, v⟩ h
    obtain ⟨hu, hv, hle, hmod⟩ := mem_roughPairs.mp h
    exact Finset.mem_sigma.mpr ⟨mem_residuePrefix.mpr ⟨hle, hmod⟩, mem_pairDivs.mpr ⟨hu, hv, rfl⟩⟩
  · intro ⟨m, u⟩ h
    obtain ⟨_, _, he⟩ := mem_pairDivs.mp (Finset.mem_sigma.mp h).2
    ext <;> simp [he]
  · intro ⟨u, v⟩ _; rfl
  · intro ⟨m, u⟩ h
    obtain ⟨_, _, he⟩ := mem_pairDivs.mp (Finset.mem_sigma.mp h).2
    rw [← he]; push_cast; rfl

theorem sum_tripDivs_eq (q n a : ℕ) :
    (∑ m ∈ residuePrefix q n a, ((tripDivs m).card : ℝ) * Real.log (m : ℝ)) =
      ∑ u ∈ roughTriples q n a, Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) := by
  classical
  have h1 : (∑ m ∈ residuePrefix q n a, ((tripDivs m).card : ℝ) * Real.log (m : ℝ)) =
      ∑ m ∈ residuePrefix q n a, ∑ _u ∈ tripDivs m, Real.log (m : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ => s.2) (fun u _ => ⟨u.1 * u.2.1 * u.2.2, u⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, u⟩ h
    obtain ⟨hm, hu⟩ := Finset.mem_sigma.mp h
    obtain ⟨hmn, hma⟩ := mem_residuePrefix.mp hm
    obtain ⟨hu1, hu2, hu3, he⟩ := mem_tripDivs.mp hu
    exact mem_roughTriples.mpr ⟨hu1, hu2, hu3, he ▸ hmn, he ▸ hma⟩
  · intro ⟨u, v, w⟩ h
    obtain ⟨hu, hv, hw, hle, hmod⟩ := mem_roughTriples.mp h
    exact Finset.mem_sigma.mpr ⟨mem_residuePrefix.mpr ⟨hle, hmod⟩, mem_tripDivs.mpr ⟨hu, hv, hw, rfl⟩⟩
  · intro ⟨m, u⟩ h
    obtain ⟨_, _, _, he⟩ := mem_tripDivs.mp (Finset.mem_sigma.mp h).2
    ext <;> simp [he]
  · intro ⟨u, v, w⟩ _; rfl
  · intro ⟨m, u⟩ h
    obtain ⟨_, _, _, he⟩ := mem_tripDivs.mp (Finset.mem_sigma.mp h).2
    rw [← he]; push_cast; rfl

theorem prefixDecomposition {q n a : ℕ} (hn : n ≤ upper) :
    (∑ k ∈ residuePrefix q n a, ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ residuePrefix q n a, roughWeight k) -
      (∑ u ∈ roughPairs q n a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 +
      (∑ u ∈ roughTriples q n a, Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) / 3 +
      (∑ k ∈ residuePrefix q n a, smallWeight k) := by
  calc
    (∑ k ∈ residuePrefix q n a, ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ residuePrefix q n a,
          (roughWeight k -
            ((pairDivs k).card : ℝ) * Real.log (k : ℝ) / 2 +
            ((tripDivs k).card : ℝ) * Real.log (k : ℝ) / 3 +
            smallWeight k) :=
      Finset.sum_congr rfl fun k hk => mangoldtDecomposition k ((mem_residuePrefix.mp hk).1.trans hn)
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_pairDivs_eq, sum_tripDivs_eq]

/-! ### Exact scaled logarithm table (48-bit precision) -/

def logTerm (a b i : ℕ) : ℕ :=
  (2 * logScale * (a - b) ^ (2 * i + 1)) / ((2 * i + 1) * (a + b) ^ (2 * i + 1))

def logLower (a b : ℕ) : ℕ := ∑ i ∈ Finset.range 16, logTerm a b i

theorem castDivBounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
      (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbR).2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hbR).2
    have h : a ≤ (a / b + 1) * b := by
      have h1 := Nat.div_add_mod a b
      have h2 := Nat.mod_lt a hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b)]
      omega
    exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem scaledLogInterval {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (hab : a ≤ 2 * b) :
    (logLower a b : ℝ) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ∧
    (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (logLower a b : ℝ) + 17 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have habR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
  let t : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbaR) (by positivity)
  have ht3 : t ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < (a : ℝ) + b)).2
    linarith
  have ht : t < 1 := by linarith
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / (b : ℝ) := by
    dsimp [t]
    have habpos : (a : ℝ) + b ≠ 0 := by positivity
    have hdiv : 1 - ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [habpos, ne_of_gt hbR, hdiv]
    ring
  let f : ℕ → ℝ := fun i => 2 * (logScale : ℝ) * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
  have hterms (i : ℕ) : (logTerm a b i : ℝ) ≤ f i ∧ f i ≤ (logTerm a b i : ℝ) + 1 := by
    have hden : 0 < (2 * i + 1) * (a + b) ^ (2 * i + 1) := by positivity
    have hfrac :
        ((2 * logScale * (a - b) ^ (2 * i + 1) : ℕ) : ℝ) /
          (((2 * i + 1) * (a + b) ^ (2 * i + 1) : ℕ) : ℝ) = f i := by
      push_cast [Nat.cast_sub hba]
      dsimp [f, t]
      rw [div_pow]
      have hplus : (a : ℝ) + b ≠ 0 := by positivity
      have hi : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hi ⊢
      field_simp [hplus, hi]
    simpa only [logTerm, hfrac] using castDivBounds (2 * logScale * (a - b) ^ (2 * i + 1)) _ hden
  have hsumLo : (logLower a b : ℝ) ≤ ∑ i ∈ Finset.range 16, f i := by
    unfold logLower; push_cast
    exact Finset.sum_le_sum (fun i _ => (hterms i).1)
  have hsumHi : (∑ i ∈ Finset.range 16, f i) ≤ (logLower a b : ℝ) + 16 := by
    calc (∑ i ∈ Finset.range 16, f i) ≤ ∑ i ∈ Finset.range 16, ((logTerm a b i : ℝ) + 1) :=
          Finset.sum_le_sum (fun i _ => (hterms i).2)
      _ = (logLower a b : ℝ) + 16 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
          simp only [logLower, Nat.cast_sum, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hscale : 0 ≤ 2 * (logScale : ℝ) := by positivity
  have htail : 2 * (logScale : ℝ) * (t ^ 33 / (1 - t ^ 2)) ≤ 1 := by
    have hpow : t ^ 33 ≤ (1 / 3 : ℝ) ^ 33 := pow_le_pow_left₀ ht0 ht3 _
    have hsq : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht3 _
    have hbottom : 0 < 1 - t ^ 2 := by norm_num at hsq; linarith
    rw [← mul_div_assoc, div_le_iff₀ hbottom]
    norm_num [logScale] at hpow hsq ⊢
    linarith
  have hlo := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div ht0 ht 16) hscale
  have hhi := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add ht0 ht 16) hscale
  rw [hratio] at hlo hhi
  rw [mul_add] at hhi
  rw [Finset.mul_sum] at hlo hhi
  change (∑ i ∈ Finset.range 16, f i) ≤ _ at hlo
  change _ ≤ (∑ i ∈ Finset.range 16, f i) + _ at hhi
  constructor
  · exact hsumLo.trans (by linarith only [hlo])
  · have hlocal : (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (∑ i ∈ Finset.range 16, f i) + 1 := by
      linarith only [hhi, htail]
    linarith only [hlocal, hsumHi]

def scaledLog (p : ℕ) : ℕ × ℕ :=
  let e := Nat.log 2 p
  let u := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * logLower 2 1 + logLower k logMantissa + z
  (m - logFudge, m + 17 * e + 18)

theorem logResidualBounds {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ v := by
  have hpos : 0 < 1 + v := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hlo : v / (1 + v) ≤ Real.log (1 + v) := by
    have heq : v / (1 + v) = 1 - (1 + v)⁻¹ := by field_simp; ring
    rw [heq]; linarith
  refine ⟨?_, ?_⟩
  · apply le_trans _ hlo
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [mul_nonneg (sq_nonneg v) hv]
  · linarith only [Real.log_le_sub_one_of_pos hpos]

set_option maxHeartbeats 1500000 in
theorem scaledLogSound {p : ℕ} (hp : 0 < p) :
    ((scaledLog p).1 : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
      (logScale : ℝ) * Real.log (p : ℝ) ≤ ((scaledLog p).2 : ℝ) := by
  let e := Nat.log 2 p
  let u : ℕ := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * logLower 2 1 + logLower k logMantissa + z
  have hu : 0 < u := by dsimp [u]; positivity
  have hbase : 0 < logMantissa := by decide
  have hlow : u ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hhigh : p < 2 * u := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    simpa [u, e, pow_succ, Nat.mul_comm] using hh
  have hklo : logMantissa ≤ k := by
    apply (Nat.le_div_iff_mul_le hu).2
    calc logMantissa * u ≤ logMantissa * p := Nat.mul_le_mul_left _ hlow
      _ = p * logMantissa := Nat.mul_comm _ _
  have hkhi : k ≤ 2 * logMantissa := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hu).2
    calc p * logMantissa < (2 * u) * logMantissa := Nat.mul_lt_mul_of_pos_right hhigh hbase
      _ = (2 * logMantissa) * u := by ring
  have hk : 0 < k := hbase.trans_le hklo
  have hr : r < u := Nat.mod_lt _ hu
  let v : ℝ := (r : ℝ) / ((u : ℝ) * (k : ℝ))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvhi : v ≤ (logMantissa : ℝ)⁻¹ := by
    dsimp [v]
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hbR : (0 : ℝ) < (logMantissa : ℝ) := by exact_mod_cast hbase
    have hrR : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hr.le
    have hkm : (logMantissa : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
    rw [← one_div, div_le_div_iff₀ (mul_pos huR hkR) hbR, one_mul]
    exact mul_le_mul hrR hkm (by positivity) huR.le
  have hpEq : (p : ℝ) = (u : ℝ) * ((k : ℝ) / (logMantissa : ℝ)) * (1 + v) := by
    have he : p * logMantissa = u * k + r := (Nat.div_add_mod (p * logMantissa) u).symm
    have heR : (p : ℝ) * (logMantissa : ℝ) = (u : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast he
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hbR : (logMantissa : ℝ) ≠ 0 := by exact_mod_cast hbase.ne'
    dsimp [v]; field_simp [huR, hkR, hbR]; linear_combination heR
  have heR : 0 ≤ (e : ℝ) := by positivity
  have hscale : 0 ≤ (logScale : ℝ) := by positivity
  have hpLog :
      Real.log (p : ℝ) =
        (e : ℝ) * Real.log 2 + Real.log ((k : ℝ) / (logMantissa : ℝ)) + Real.log (1 + v) := by
    rw [hpEq, Real.log_mul (by positivity) (by linarith : 1 + v ≠ 0),
      Real.log_mul (by positivity) (by positivity)]
    have huEq : (u : ℝ) = 2 ^ e := by dsimp [u]; push_cast; rfl
    rw [huEq, Real.log_pow]
  have hfloor : (z : ℝ) ≤ (logScale : ℝ) * v ∧ (logScale : ℝ) * v ≤ (z : ℝ) + 1 := by
    have h := castDivBounds (logScale * r) (u * k) (Nat.mul_pos hu hk)
    push_cast at h; simpa [z, v, mul_div_assoc] using h
  have hremSq : (logScale : ℝ) * v ^ 2 ≤ (logFudge : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvhi 2) hscale
    exact h.trans (by norm_num [logScale, logMantissa, logFudge])
  have hzLow : (z : ℝ) - (logFudge : ℝ) ≤ (logScale : ℝ) * Real.log (1 + v) := by
    have h := mul_le_mul_of_nonneg_left (logResidualBounds hv).1 hscale
    linarith only [h, hfloor.1, hremSq]
  have hzHigh : (logScale : ℝ) * Real.log (1 + v) ≤ (z : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left (logResidualBounds hv).2 hscale).trans hfloor.2
  have htwo := scaledLogInterval (a := 2) (b := 1) (by decide) (by decide) (by decide)
  have htwoLo := mul_le_mul_of_nonneg_left htwo.1 heR
  have htwoHi := mul_le_mul_of_nonneg_left htwo.2 heR
  have hkLog := scaledLogInterval hbase hklo hkhi
  have hmLo : (m : ℝ) - (logFudge : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) := by
    norm_num only [logFudge, Nat.cast_ofNat] at hzLow
    dsimp [m]; push_cast; rw [hpLog]; linarith only [htwoLo, hkLog.1, hzLow]
  have hmHi : (logScale : ℝ) * Real.log (p : ℝ) ≤ (m : ℝ) + 17 * (e : ℝ) + 18 := by
    dsimp [m]; push_cast; rw [hpLog]; linarith only [htwoHi, hkLog.2, hzHigh]
  change ((m - logFudge : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((m + 17 * e + 18 : ℕ) : ℝ)
  refine ⟨?_, by exact_mod_cast hmHi⟩
  by_cases hm : logFudge ≤ m
  · rwa [Nat.cast_sub hm]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), Nat.cast_zero]
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact mul_nonneg hscale (Real.log_nonneg hpR)

def Within (P : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → P i

theorem withinJoin (P : ℕ → Prop) (lo mid hi : ℕ)
    (l : Within P lo mid) (r : Within P mid hi) : Within P lo hi := by
  intro i hl hr
  by_cases h : i < mid
  · exact l i hl h
  · exact r i (by omega) hr

def natEvery (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, first => if f first then natEvery f n (first + 1) else false

theorem natEvery_cover (f : ℕ → Bool) (len first : ℕ) (checked : natEvery f len first = true) :
    Within (fun i => f i = true) first (first + len) := by
  induction len generalizing first with
  | zero => intro i h h'; omega
  | succ n ih =>
    rw [natEvery] at checked
    cases h : f first with
    | false => simp only [h, Bool.false_eq_true, ite_false] at checked
    | true =>
      simp only [h, ite_true] at checked
      intro i hlo hhi
      by_cases he : i = first
      · simpa only [he] using h
      · exact ih (first + 1) checked i (by omega) (by omega)


def mantissaRead (i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight mantissaPacked (Nat.mul 48 i)) 0xffffffffffff

def mantissaMatches (i : ℕ) : Bool :=
  Nat.beq (mantissaRead i) (logLower (8192 + i) 8192)

abbrev LogTableOK := Within (fun i => mantissaMatches i = true) 0 8192

def mantissaFast (k : ℕ) : ℕ :=
  if 8192 ≤ k ∧ k < 16384 then mantissaRead (k - 8192) else logLower k 8192

theorem mantissaFast_eq (h : LogTableOK) (k : ℕ) :
    mantissaFast k = logLower k logMantissa := by
  unfold mantissaFast
  split
  · rename_i hk
    have he := Nat.eq_of_beq_eq_true (h (k - 8192) (Nat.zero_le _) (by omega))
    simpa only [Nat.add_sub_of_le hk.1, logMantissa] using he
  · rfl

def fastLog (p : ℕ) : ℕ × ℕ :=
  let e := p.log2
  let u := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * 195103586505159 + mantissaFast k + z
  (m - logFudge, m + 17 * e + 18)

def mantissaFastWith (mTab k : ℕ) : ℕ :=
  if Nat.ble 8192 k && Nat.blt k 16384 then
    Nat.land (Nat.shiftRight mTab (Nat.mul 48 (Nat.sub k 8192))) 0xffffffffffff
  else logLower k 8192

theorem mantissaFastWith_eq (k : ℕ) :
    mantissaFastWith mantissaPacked k = mantissaFast k := by
  unfold mantissaFastWith mantissaFast mantissaRead
  by_cases hk : 8192 ≤ k ∧ k < 16384
  · have hb : (Nat.ble 8192 k && Nat.blt k 16384) = true := by
      simp [Nat.ble_eq, Nat.blt_eq, hk.1, hk.2]
    simp only [hb, ite_true, hk.1, hk.2, and_self]; rfl
  · have hb : (Nat.ble 8192 k && Nat.blt k 16384) = false := by
      cases h : (Nat.ble 8192 k && Nat.blt k 16384) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
        exact absurd h hk
    simp only [hb, Bool.false_eq_true, ite_false, hk]

def fastLogWith (mTab p : ℕ) : ℕ × ℕ :=
  let e := p.log2
  let u := Nat.shiftLeft 1 e
  let pm := Nat.mul p 8192
  let k := Nat.shiftRight pm e
  let r := Nat.land pm (Nat.sub u 1)
  let z := Nat.div (Nat.shiftLeft r 48) (Nat.mul u k)
  let m := Nat.add (Nat.add (Nat.mul e 195103586505159) (mantissaFastWith mTab k)) z
  (Nat.sub m logFudge, Nat.add (Nat.add m (Nat.mul 17 e)) 18)

theorem fastLogWith_eq (p : ℕ) : fastLogWith mantissaPacked p = fastLog p := by
  unfold fastLogWith fastLog
  have hu : Nat.shiftLeft 1 p.log2 = 2 ^ p.log2 := by
    rw [show Nat.shiftLeft 1 p.log2 = 1 <<< p.log2 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  have hk : Nat.shiftRight (Nat.mul p 8192) p.log2 = (p * logMantissa) / 2 ^ p.log2 := by
    rw [show Nat.shiftRight (Nat.mul p 8192) p.log2 = (p * 8192) >>> p.log2 from rfl,
      Nat.shiftRight_eq_div_pow]; rfl
  have hr : Nat.land (Nat.mul p 8192) (Nat.sub (Nat.shiftLeft 1 p.log2) 1) = Nat.mod (p * logMantissa) (2 ^ p.log2) := by
    rw [hu]
    change (p * 8192) &&& (2 ^ p.log2 - 1) = (p * 8192) % 2 ^ p.log2
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have hz : ∀ r, Nat.shiftLeft r 48 = logScale * r := by
    intro r
    rw [show Nat.shiftLeft r 48 = r <<< 48 from rfl, Nat.shiftLeft_eq, logScale, Nat.mul_comm]
  dsimp only
  rw [hk, hr, hu, hz, mantissaFastWith_eq]
  rfl

theorem fastLog_eq (h : LogTableOK) (p : ℕ) : fastLog p = scaledLog p := by
  have hf : mantissaFast = fun x => logLower x logMantissa := funext (mantissaFast_eq h)
  have hc : logLower 2 1 = 195103586505159 := by decide +kernel
  unfold fastLog
  rw [← hc, hf, Nat.log2_eq_log_two]
  rfl

set_option maxHeartbeats 4000000 in
theorem tableOK : LogTableOK := by
  have h0 : natEvery mantissaMatches 2048 0 = true := by decide +kernel
  have h1 : natEvery mantissaMatches 2048 2048 = true := by decide +kernel
  have h2 : natEvery mantissaMatches 2048 4096 = true := by decide +kernel
  have h3 : natEvery mantissaMatches 2048 6144 = true := by decide +kernel
  exact withinJoin _ 0 4096 8192
    (withinJoin _ 0 2048 4096 (natEvery_cover _ 2048 0 h0) (natEvery_cover _ 2048 2048 h1))
    (withinJoin _ 4096 6144 8192 (natEvery_cover _ 2048 4096 h2) (natEvery_cover _ 2048 6144 h3))

def tabLo (S : ℕ) : ℕ := (fastLog (3 * S + 1)).1 >>> 28
def tabHi (S : ℕ) : ℕ := ((fastLog (3 * S)).2 >>> 28) + 1

def tabLoFast (mTab S : ℕ) : ℕ := Nat.shiftRight (fastLogWith mTab (Nat.add (Nat.mul 3 S) 1)).1 28
def tabHiFast (mTab S : ℕ) : ℕ := Nat.add (Nat.shiftRight (fastLogWith mTab (Nat.mul 3 S)).2 28) 1

theorem tabLoFast_eq (S : ℕ) : tabLoFast mantissaPacked S = tabLo S := by
  unfold tabLoFast tabLo; rw [show Nat.add (Nat.mul 3 S) 1 = 3 * S + 1 from rfl, fastLogWith_eq]; rfl

theorem tabHiFast_eq (S : ℕ) : tabHiFast mantissaPacked S = tabHi S := by
  unfold tabHiFast tabHi; rw [show Nat.mul 3 S = 3 * S from rfl, fastLogWith_eq]; rfl

theorem tabLo_le_log {S n : ℕ} (hn : 3 * S + 1 ≤ n) :
    ((tabLo S : ℝ) / (2 ^ 20 : ℝ)) ≤ Real.log (n : ℝ) := by
  have hs := (scaledLogSound (by omega : 0 < 3 * S + 1)).1
  rw [← fastLog_eq tableOK] at hs
  have hlog : Real.log ((3 * S + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hdiv : ((tabLo S : ℕ) : ℝ) * (2 ^ 28 : ℝ) ≤ ((fastLog (3 * S + 1)).1 : ℝ) := by
    unfold tabLo
    rw [Nat.shiftRight_eq_div_pow]
    exact_mod_cast Nat.div_mul_le_self (fastLog (3 * S + 1)).1 (2 ^ 28)
  have hls : (logScale : ℝ) = (2 ^ 20 : ℝ) * (2 ^ 28 : ℝ) := by norm_num [logScale]
  rw [hls] at hs
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have h28 : (0 : ℝ) < 2 ^ 28 := by positivity
  rw [div_le_iff₀ h20]
  have : ((tabLo S : ℕ) : ℝ) * (2 ^ 28 : ℝ) ≤ Real.log (n : ℝ) * ((2 ^ 20 : ℝ) * (2 ^ 28 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg h20.le h28.le)
    linarith
  nlinarith

theorem log_le_tabHi {S n : ℕ} (hn0 : 0 < n) (hn : n ≤ 3 * S) :
    Real.log (n : ℝ) ≤ ((tabHi S : ℝ) / (2 ^ 20 : ℝ)) := by
  have hS : 0 < 3 * S := lt_of_lt_of_le hn0 hn
  have hs := (scaledLogSound hS).2
  rw [← fastLog_eq tableOK] at hs
  have hlog : Real.log (n : ℝ) ≤ Real.log ((3 * S : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn)
  have hdiv : ((fastLog (3 * S)).2 : ℝ) ≤ ((tabHi S : ℕ) : ℝ) * (2 ^ 28 : ℝ) := by
    unfold tabHi
    rw [Nat.shiftRight_eq_div_pow]
    have hnat : (fastLog (3 * S)).2 ≤ ((fastLog (3 * S)).2 / 2 ^ 28 + 1) * 2 ^ 28 := by
      have h1 := Nat.div_add_mod (fastLog (3 * S)).2 (2 ^ 28)
      have h2 := Nat.mod_lt (fastLog (3 * S)).2 (by positivity : 0 < 2 ^ 28)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((fastLog (3 * S)).2 / 2 ^ 28)]
      omega
    exact_mod_cast hnat
  have hls : (logScale : ℝ) = (2 ^ 20 : ℝ) * (2 ^ 28 : ℝ) := by norm_num [logScale]
  rw [hls] at hs
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have h28 : (0 : ℝ) < 2 ^ 28 := by positivity
  rw [le_div_iff₀ h20]
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg h20.le h28.le)
  nlinarith

theorem tabLo_le_tabHi {S W : ℕ} (hW : 0 < W) : tabLo S ≤ tabHi (S + W) := by
  have h1 := tabLo_le_log (S := S) (n := 3 * S + 1) le_rfl
  have h2 := log_le_tabHi (S := S + W) (n := 3 * S + 1) (by omega) (by omega)
  have h3 : ((tabLo S : ℝ) / (2 ^ 20 : ℝ)) ≤ ((tabHi (S + W) : ℝ) / (2 ^ 20 : ℝ)) := h1.trans h2
  have h4 : (tabLo S : ℝ) ≤ (tabHi (S + W) : ℝ) := by
    have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
    exact (div_le_div_iff_of_pos_right h20).mp h3
  exact_mod_cast h4

/-! ### Fast small-prime list and small-prime contribution bound (smallCap = 2400) -/

def smallPrimesList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557]

def isPrimeFast562 (n : ℕ) : Bool :=
  Nat.ble 2 n &&
    ([2, 3, 5, 7, 11, 13, 17, 19, 23].all fun d => Nat.ble n d || !(Nat.beq (Nat.mod n d) 0))

theorem prime_imp_isPrimeFast562 {p : ℕ} (hp : p.Prime) : isPrimeFast562 p = true := by
  unfold isPrimeFast562
  rw [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hp.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  rw [Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]
  by_cases hle : p ≤ d
  · exact Or.inl hle
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1 <;> omega

def smallPrimesCoverOk : Bool :=
  natEvery (fun n => !(isPrimeFast562 n) || smallPrimesList.any (fun p => Nat.beq p n)) 563 0

theorem smallPrimesCover_ok : smallPrimesCoverOk = true := by decide +kernel

theorem prime_le_562_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ cutoff) : p ∈ smallPrimesList := by
  have hcov := natEvery_cover _ 563 0 smallPrimesCover_ok p (Nat.zero_le p) (by change p ≤ 562 at hle; omega)
  dsimp only at hcov
  have hpf := prime_imp_isPrimeFast562 hp
  rw [hpf] at hcov
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Nat.beq_eq] at hcov
  rcases hcov with ⟨q, hq, hqp⟩
  rwa [← hqp]

def smallCapSum : ℕ :=
  (smallPrimesList.map fun p => Nat.log p upper * (fastLog p).2).foldl (· + ·) 0

theorem smallCapSum_le : smallCapSum ≤ smallCap * logScale := by decide +kernel

theorem smallWeight_nonneg (k : ℕ) : 0 ≤ smallWeight k := by
  unfold smallWeight
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem sum_toFinset_le_list {f : ℕ → ℕ} : ∀ (l : List ℕ),
    (∑ p ∈ l.toFinset, f p) ≤ (l.map f).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      exact (sum_toFinset_le_list xs).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hx]
      exact Nat.add_le_add_left (sum_toFinset_le_list xs) _

theorem smallWeight_sum_le_primes (M N : ℕ) (hM : cutoff < M) :
    (∑ k ∈ Finset.range (N + 1), smallWeight k) ≤
      ∑ p ∈ (Finset.range M).filter Nat.Prime, (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
  let P : Finset ℕ := (Finset.range M).filter Nat.Prime
  let F : Finset (ℕ × ℕ) :=
    P.biUnion fun p => (Finset.Icc 1 (Nat.log p N)).image fun j => (p, j)
  have hsumF : (∑ u ∈ F, Real.log ((u.1 : ℕ) : ℝ)) = ∑ p ∈ P, (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image]
      · simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      · intro a _ b _ h; exact (Prod.mk.inj h).2
    · intro p1 _ p2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j2, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [← hsumF]
  let _ : DecidablePred (fun k => smallWeight k ≠ 0) := Classical.decPred _
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k => smallWeight k ≠ 0)
  let φ : ℕ → ℕ × ℕ := fun k => (k.minFac, k.factorization k.minFac)
  have hsub_nz : (∑ k ∈ Finset.range (N + 1), smallWeight k) = ∑ k ∈ S, smallWeight k :=
    (Finset.sum_filter_ne_zero _).symm
  rw [hsub_nz]
  have hcard : ∀ k ∈ S,
      φ k ∈ F ∧ smallWeight k = Real.log ((φ k).1 : ℝ) := by
    intro k hk
    obtain ⟨hkr, hnz⟩ := Finset.mem_filter.mp hk
    have hku : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hle_c : k.minFac ≤ cutoff := by
      by_contra hgt; exact hnz (ite_eq_right hgt)
    have hvm : ArithmeticFunction.vonMangoldt k ≠ 0 := by
      simpa [smallWeight, hle_c] using hnz
    have hpp : IsPrimePow k := by
      by_contra hnot; exact hvm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    obtain ⟨p, j, hp, hj, rfl⟩ := hpp
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hj1 : 1 ≤ j := hj
    have hjne : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
    have h1 : 1 < p ^ j := one_lt_pow₀ hp'.one_lt hjne
    have hne1 : p ^ j ≠ 1 := ne_of_gt h1
    have hmf : (p ^ j).minFac = p := by
      have hd : (p ^ j).minFac ∣ p ^ j := Nat.minFac_dvd _
      have hmfp : (p ^ j).minFac.Prime := Nat.minFac_prime hne1
      exact ((Nat.dvd_prime hp').mp (hmfp.dvd_of_dvd_pow hd)).resolve_left hmfp.ne_one
    have hfac : (p ^ j).factorization p = j := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp'.factorization_self, smul_eq_mul, mul_one]
    have hjle : j ≤ Nat.log p N := Nat.le_log_of_pow_le hp'.one_lt hku
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hmf] at hle_c; omega), hp'⟩
    refine ⟨?_, ?_⟩
    · show ((p ^ j).minFac, (p ^ j).factorization (p ^ j).minFac) ∈ F
      rw [hmf, hfac]
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjle⟩, rfl⟩⟩
    · show smallWeight (p ^ j) = Real.log (((p ^ j).minFac : ℕ) : ℝ)
      rw [smallWeight, ite_eq_left hle_c, hmf,
        ArithmeticFunction.vonMangoldt_apply_pow hjne,
        ArithmeticFunction.vonMangoldt_apply_prime hp']
  have hinj : ∀ k1 ∈ S, ∀ k2 ∈ S, φ k1 = φ k2 → k1 = k2 := by
    intro k1 hk1 k2 hk2 heq
    have get_eq : ∀ k, k ∈ S → k = k.minFac ^ (k.factorization k.minFac) := by
      intro k hk
      obtain ⟨_, hnz⟩ := Finset.mem_filter.mp hk
      have hle_c : k.minFac ≤ cutoff := by by_contra hgt; exact hnz (ite_eq_right hgt)
      have hvm : ArithmeticFunction.vonMangoldt k ≠ 0 := by simpa [smallWeight, hle_c] using hnz
      have hpp : IsPrimePow k := by
        by_contra hnot; exact hvm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨p, j, hp, hj, rfl⟩ := hpp
      have hp' : p.Prime := Nat.prime_iff.mpr hp
      have hjne : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj
      have h1 : 1 < p ^ j := one_lt_pow₀ hp'.one_lt hjne
      have hne1 : p ^ j ≠ 1 := ne_of_gt h1
      have hmf : (p ^ j).minFac = p :=
        ((Nat.dvd_prime hp').mp ((Nat.minFac_prime hne1).dvd_of_dvd_pow (Nat.minFac_dvd _))).resolve_left
          (Nat.minFac_prime hne1).ne_one
      rw [hmf, Nat.factorization_pow, Finsupp.smul_apply, hp'.factorization_self, smul_eq_mul, mul_one]
    have h1 : k1.minFac = k2.minFac := (Prod.mk.inj heq).1
    have h2 : k1.factorization k1.minFac = k2.factorization k2.minFac := (Prod.mk.inj heq).2
    rw [get_eq k1 hk1, get_eq k2 hk2, h2, h1]
  calc (∑ k ∈ S, smallWeight k)
      = ∑ k ∈ S, Real.log ((φ k).1 : ℝ) :=
        Finset.sum_congr rfl fun k hk => (hcard k hk).2
    _ = ∑ u ∈ S.image φ, Real.log ((u.1 : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun (u : ℕ × ℕ) => Real.log ((u.1 : ℕ) : ℝ))
          (fun a ha b hb h => hinj a ha b hb h)).symm
    _ ≤ ∑ u ∈ F, Real.log ((u.1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          exact (hcard k hk).1
        · intro u hu _
          rcases Finset.mem_biUnion.mp hu with ⟨p, hpP, hj⟩
          rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
          have hp' : p.Prime := (Finset.mem_filter.mp hpP).2
          exact Real.log_nonneg (by exact_mod_cast hp'.one_le)

theorem smallWeight_sum_bounds {q n a : ℕ} (hn : n ≤ upper) :
    0 ≤ (∑ k ∈ residuePrefix q n a, smallWeight k) ∧
      (∑ k ∈ residuePrefix q n a, smallWeight k) ≤ (smallCap : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun k _ => smallWeight_nonneg k
  have hsub : residuePrefix q n a ⊆ Finset.range (upper + 1) := fun k hk => by
    have := (mem_residuePrefix.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  have hle1 : (∑ k ∈ residuePrefix q n a, smallWeight k) ≤
      ∑ k ∈ Finset.range (upper + 1), smallWeight k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => smallWeight_nonneg k
  have hle2 := smallWeight_sum_le_primes 563 upper (by decide)
  set P := (Finset.range 563).filter Nat.Prime
  have hle3 : (∑ p ∈ P, (Nat.log p upper : ℝ) * Real.log (p : ℝ)) ≤ (smallCap : ℝ) := by
    have hls : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; positivity
    apply (le_of_mul_le_mul_left · hls)
    rw [Finset.mul_sum]
    have hterm : ∀ p ∈ P,
        (logScale : ℝ) * ((Nat.log p upper : ℝ) * Real.log (p : ℝ)) ≤
          ((Nat.log p upper * (fastLog p).2 : ℕ) : ℝ) := by
      intro p hpP
      have hp' : p.Prime := (Finset.mem_filter.mp hpP).2
      have hsc := (scaledLogSound hp'.pos).2
      rw [← fastLog_eq tableOK] at hsc
      push_cast
      have hnn : (0 : ℝ) ≤ (Nat.log p upper : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hsc hnn
      linarith
    have hPsub : P ⊆ smallPrimesList.toFinset := by
      intro p hpP
      obtain ⟨hpr, hp'⟩ := Finset.mem_filter.mp hpP
      have hlt := Finset.mem_range.mp hpr
      exact List.mem_toFinset.mpr (prime_le_562_mem hp' (by change p ≤ 562; omega))
    have hfold : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· + ·) acc = acc + l.sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp [List.foldl, ih]; omega
    have hsum_le : (∑ p ∈ P, Nat.log p upper * (fastLog p).2) ≤ smallCapSum := by
      calc (∑ p ∈ P, Nat.log p upper * (fastLog p).2)
          ≤ ∑ p ∈ smallPrimesList.toFinset, Nat.log p upper * (fastLog p).2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => Nat.zero_le _)
        _ ≤ (smallPrimesList.map fun p => Nat.log p upper * (fastLog p).2).sum :=
            sum_toFinset_le_list smallPrimesList
        _ = smallCapSum := by unfold smallCapSum; rw [hfold, Nat.zero_add]
    calc (∑ p ∈ P, (logScale : ℝ) * ((Nat.log p upper : ℝ) * Real.log (p : ℝ)))
        ≤ ∑ p ∈ P, ((Nat.log p upper * (fastLog p).2 : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((∑ p ∈ P, Nat.log p upper * (fastLog p).2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (smallCapSum : ℝ) := by exact_mod_cast hsum_le
      _ ≤ ((smallCap * logScale : ℕ) : ℝ) := by exact_mod_cast smallCapSum_le
      _ = (logScale : ℝ) * (smallCap : ℝ) := by push_cast; ring
  exact hle1.trans (hle2.trans hle3)

/-! ### Wheel-6 representation and grouped-mask rough sieve (cutoff = 562) -/

def val6 (A j : ℕ) : ℕ := A + 3 * j + 1 + j % 2

theorem val6_add (A j k : ℕ) : val6 A (j + 2 * k) = val6 A j + 6 * k := by
  unfold val6; omega

theorem val6_base (b j : ℕ) : val6 (6 * b) j = val6 0 (j + 2 * b) := by
  unfold val6; omega

theorem val6_mod2 (A j : ℕ) (hA : A % 2 = 0) : val6 A j % 2 = 1 := by
  unfold val6; omega

theorem val6_mod3 (A j : ℕ) (hA : A % 3 = 0) : val6 A j % 3 ≠ 0 := by
  unfold val6; omega

theorem val6_strictMono (A : ℕ) : StrictMono (val6 A) := by
  intro i j h; unfold val6; omega

theorem val6_range {S j W : ℕ} (hj : j < W) :
    3 * S + 1 ≤ val6 0 (S + j) ∧ val6 0 (S + j) ≤ 3 * (S + W) := by
  unfold val6; omega

noncomputable def repK (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      Bool.rec (brk (ih y (Nat.add s s))) (brk (ih 0 (Nat.add s s))) (Nat.beq y 0)) k

theorem repK_zero (x s : ℕ) : repK 0 x s = x := rfl

theorem repK_succ (k x s : ℕ) :
    repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := by
  show Bool.rec (motive := fun _ => ℕ)
      (brk (repK k (Nat.lor x (Nat.shiftLeft x s)) (Nat.add s s)))
      (brk (repK k 0 (Nat.add s s)))
      (Nat.beq (Nat.lor x (Nat.shiftLeft x s)) 0) = _
  unfold brk
  cases hb : Nat.beq (Nat.lor x (Nat.shiftLeft x s)) 0
  · rfl
  · have hz := Nat.eq_of_beq_eq_true hb
    change repK k 0 (s + s) = repK k (Nat.lor x (Nat.shiftLeft x s)) (s + s)
    rw [hz]

theorem testBit_repK (k x s i : ℕ) :
    (repK k x s).testBit i = true ↔
      ∃ t < 2 ^ k, s * t ≤ i ∧ x.testBit (i - s * t) = true := by
  induction k generalizing x s i with
  | zero =>
    rw [repK_zero]
    constructor
    · intro h; exact ⟨0, by decide, Nat.zero_le _, by simpa using h⟩
    · rintro ⟨t, ht, _, h⟩
      have : t = 0 := by omega
      subst this; simpa using h
  | succ k ih =>
    rw [repK_succ, ih]
    constructor
    · rintro ⟨t, ht, hle, hbit⟩
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff] at hbit
      have hst : (s + s) * t = s * (2 * t) := by ring
      rcases hbit with h1 | ⟨h2, h3⟩
      · refine ⟨2 * t, by rw [pow_succ]; omega, by linarith, ?_⟩
        rwa [← hst]
      · have hst1 : s * (2 * t + 1) = (s + s) * t + s := by ring
        refine ⟨2 * t + 1, by rw [pow_succ]; omega, by omega, ?_⟩
        have e : i - (s + s) * t - s = i - s * (2 * t + 1) := by rw [hst1]; omega
        rwa [← e]
    · rintro ⟨t, ht, hle, hbit⟩
      have ht2 : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
      have hst2 : (s + s) * (t / 2) = s * (2 * (t / 2)) := by ring
      have hle2 : (s + s) * (t / 2) ≤ s * t := by
        rw [hst2]; exact Nat.mul_le_mul_left s (by omega)
      refine ⟨t / 2, by rw [pow_succ] at ht; omega, hle2.trans hle, ?_⟩
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff]
      rcases Nat.mod_two_eq_zero_or_one t with hp | hp
      · left
        have e : (s + s) * (t / 2) = s * t := by
          rw [hst2, show 2 * (t / 2) = t by omega]
        rwa [e]
      · right
        have e0 : (s + s) * (t / 2) + s = s * t := by
          rw [hst2]; have : 2 * (t / 2) + 1 = t := by omega
          calc s * (2 * (t / 2)) + s = s * (2 * (t / 2) + 1) := by ring
            _ = s * t := by rw [this]
        have e1 : s ≤ i - (s + s) * (t / 2) := by omega
        have e2 : i - (s + s) * (t / 2) - s = i - s * t := by omega
        exact ⟨e1, by rwa [e2]⟩

theorem repK_seed_testBit {k per j1 j5 i : ℕ} (hper : 0 < per) (h1 : j1 < per) (h5 : j5 < per) :
    (repK k (1 <<< j1 ||| 1 <<< j5) per).testBit i = true ↔
      i / per < 2 ^ k ∧ (i % per = j1 ∨ i % per = j5) := by
  rw [testBit_repK]
  simp only [Nat.one_shiftLeft]
  constructor
  · rintro ⟨t, ht, hle, hbit⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff, decide_eq_true_iff] at hbit
    rcases hbit with hb | hb
    · have e : i = j1 + per * t := by omega
      refine ⟨?_, Or.inl ?_⟩
      · rw [e, Nat.add_mul_div_left _ _ hper, Nat.div_eq_of_lt h1]; omega
      · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · have e : i = j5 + per * t := by omega
      refine ⟨?_, Or.inr ?_⟩
      · rw [e, Nat.add_mul_div_left _ _ hper, Nat.div_eq_of_lt h5]; omega
      · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]
  · rintro ⟨hlt, hm⟩
    refine ⟨i / per, hlt, Nat.mul_div_le i per, ?_⟩
    have e : i - per * (i / per) = i % per := by
      have := Nat.div_add_mod i per; omega
    rw [e, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff, decide_eq_true_iff]
    rcases hm with h | h
    · left; exact h.symm
    · right; exact h.symm

noncomputable def pat6XK (Lp d j1 j5 : ℕ) : ℕ :=
  let per := Nat.mul 2 d
  let n := Nat.succ (Nat.div Lp per)
  let k := Nat.log2 n
  let u := repK k (Nat.lor (Nat.shiftLeft 1 j1) (Nat.shiftLeft 1 j5)) per
  Nat.lor u (Nat.shiftLeft u (Nat.mul (Nat.sub n (Nat.shiftLeft 1 k)) per))

theorem pat6XK_testBit {Lp d j1 j5 i : ℕ} (hd : 0 < d) (h1 : j1 < 2 * d) (h5 : j5 < 2 * d)
    (hi : i < Lp) :
    (pat6XK Lp d j1 j5).testBit i = true ↔
      (i % (2 * d) = j1 ∨ i % (2 * d) = j5) := by
  unfold pat6XK
  have hper : 0 < 2 * d := by omega
  set n := Lp / (2 * d) + 1 with hn
  set k := Nat.log2 n with hk
  have hn0 : n ≠ 0 := by rw [hn]; exact Nat.succ_ne_zero _
  have hk1 : 2 ^ k ≤ n := Nat.log2_self_le hn0
  have hk2 : n < 2 ^ (k + 1) := Nat.lt_log2_self
  have hk2' : n < 2 * 2 ^ k := by rw [pow_succ] at hk2; omega
  change ((repK k (1 <<< j1 ||| 1 <<< j5) (2 * d)) |||
    ((repK k (1 <<< j1 ||| 1 <<< j5) (2 * d)) <<< ((n - 1 <<< k) * (2 * d)))).testBit i = true ↔ _
  rw [Nat.one_shiftLeft k, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_iff, repK_seed_testBit hper h1 h5,
    repK_seed_testBit hper h1 h5]
  have hq : i / (2 * d) ≤ n - 1 := by
    have : i / (2 * d) ≤ Lp / (2 * d) := Nat.div_le_div_right hi.le
    omega
  constructor
  · rintro (⟨-, h⟩ | ⟨hge, -, h⟩)
    · exact h
    · have e : i = (i - (n - 2 ^ k) * (2 * d)) + (2 * d) * (n - 2 ^ k) := by
        have : (n - 2 ^ k) * (2 * d) = (2 * d) * (n - 2 ^ k) := Nat.mul_comm _ _
        omega
      rw [e, Nat.add_mul_mod_self_left]; exact h
  · intro h
    by_cases hlt : i / (2 * d) < 2 ^ k
    · exact Or.inl ⟨hlt, h⟩
    · right
      have hge' : (n - 2 ^ k) * (2 * d) ≤ i := by
        have h1' : n - 2 ^ k ≤ i / (2 * d) := by omega
        calc (n - 2 ^ k) * (2 * d) ≤ (i / (2 * d)) * (2 * d) := Nat.mul_le_mul_right _ h1'
          _ ≤ i := Nat.div_mul_le_self i (2 * d)
      have e : i = (i - (n - 2 ^ k) * (2 * d)) + (2 * d) * (n - 2 ^ k) := by
        have : (n - 2 ^ k) * (2 * d) = (2 * d) * (n - 2 ^ k) := Nat.mul_comm _ _
        omega
      refine ⟨hge', ?_, ?_⟩
      · have hdiv : i / (2 * d) = (i - (n - 2 ^ k) * (2 * d)) / (2 * d) + (n - 2 ^ k) := by
          conv_lhs => rw [e]
          rw [Nat.add_mul_div_left _ _ hper]
        omega
      · have hmod : i % (2 * d) = (i - (n - 2 ^ k) * (2 * d)) % (2 * d) := by
          conv_lhs => rw [e]
          rw [Nat.add_mul_mod_self_left]
        rw [← hmod]; exact h

def SeedOk (d j1 j5 : ℕ) : Prop :=
  j1 % 2 = 0 ∧ j5 % 2 = 1 ∧ j1 < 2 * d ∧ j5 < 2 * d ∧ d ∣ val6 0 j1 ∧ d ∣ val6 0 j5

theorem seed_dvd_iff {d j1 j5 : ℕ} (hd : 0 < d) (hc : Nat.Coprime d 6) (hs : SeedOk d j1 j5)
    (i : ℕ) : d ∣ val6 0 i ↔ (i % (2 * d) = j1 ∨ i % (2 * d) = j5) := by
  obtain ⟨he1, ho5, hl1, hl5, hd1, hd5⟩ := hs
  have h2d : 0 < 2 * d := by omega
  have hi : i = i % (2 * d) + 2 * (d * (i / (2 * d))) := by
    have := Nat.div_add_mod i (2 * d)
    have e : 2 * d * (i / (2 * d)) = 2 * (d * (i / (2 * d))) := by ring
    omega
  have hval : val6 0 i = val6 0 (i % (2 * d)) + d * (6 * (i / (2 * d))) := by
    conv_lhs => rw [hi]
    rw [val6_add]; ring
  have hred : d ∣ val6 0 i ↔ d ∣ val6 0 (i % (2 * d)) := by
    rw [hval]; exact (Nat.dvd_add_iff_left (Dvd.intro _ rfl)).symm
  rw [hred]
  set r := i % (2 * d) with hr
  have hrl : r < 2 * d := Nat.mod_lt _ h2d
  have key : ∀ a c : ℕ, a < 2 * d → c < 2 * d → a % 2 = c % 2 →
      d ∣ val6 0 a → d ∣ val6 0 c → a ≤ c → a = c := by
    intro a c ha hc' hpar hda hdc hac
    have e : val6 0 c = val6 0 a + 6 * ((c - a) / 2) := by unfold val6; omega
    have h6 : d ∣ 6 * ((c - a) / 2) := by
      rw [e] at hdc; exact (Nat.dvd_add_right hda).mp hdc
    have h7 : d ∣ (c - a) / 2 := hc.dvd_of_dvd_mul_left h6
    have h8 : (c - a) / 2 < d := by omega
    have h9 : (c - a) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt h7 h8
    omega
  constructor
  · intro hdr
    rcases Nat.mod_two_eq_zero_or_one r with hp | hp
    · left
      rcases le_total r j1 with h | h
      · exact key r j1 hrl hl1 (by omega) hdr hd1 h
      · exact (key j1 r hl1 hrl (by omega) hd1 hdr h).symm
    · right
      rcases le_total r j5 with h | h
      · exact key r j5 hrl hl5 (by omega) hdr hd5 h
      · exact (key j5 r hl5 hrl (by omega) hd5 hdr h).symm
  · rintro (h | h)
    · rw [h]; exact hd1
    · rw [h]; exact hd5

/-! ### 47 grouped prime masks covering all 100 primes in [5, 562] -/

def grp562 : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(247865, [(5,8,1), (557,928,185), (89,148,29)]),
   (256543, [(7,2,11), (547,182,911), (67,22,111)]),
   (255893, [(11,18,3), (541,180,901), (43,14,71)]),
   (251563, [(13,4,21), (523,174,871), (37,12,61)]),
   (256853, [(17,28,5), (521,868,173), (29,48,9)]),
   (222433, [(19,6,31), (509,848,169), (23,38,7)]),
   (15593, [(31,10,51), (503,838,167)]),
   (20459, [(41,68,13), (499,166,831)]),
   (23077, [(47,78,15), (491,818,163)]),
   (25811, [(53,88,17), (487,162,811)]),
   (28261, [(59,98,19), (479,798,159)]),
   (28487, [(61,20,101), (467,778,155)]),
   (32873, [(71,118,23), (463,154,771)]),
   (33653, [(73,24,121), (461,768,153)]),
   (36103, [(79,26,131), (457,152,761)]),
   (37267, [(83,138,27), (449,748,149)]),
   (42971, [(97,32,161), (443,738,147)]),
   (44339, [(101,168,33), (439,146,731)]),
   (44599, [(103,34,171), (433,144,721)]),
   (46117, [(107,178,35), (431,718,143)]),
   (45889, [(109,36,181), (421,140,701)]),
   (47347, [(113,188,37), (419,698,139)]),
   (51943, [(127,42,211), (409,136,681)]),
   (52531, [(131,218,43), (401,668,133)]),
   (54389, [(137,228,45), (397,132,661)]),
   (54071, [(139,46,231), (389,648,129)]),
   (57067, [(149,248,49), (383,638,127)]),
   (57229, [(151,50,251), (379,126,631)]),
   (58561, [(157,52,261), (373,124,621)]),
   (59821, [(163,54,271), (367,122,611)]),
   (59953, [(167,278,55), (359,598,119)]),
   (61069, [(173,288,57), (353,588,117)]),
   (62471, [(179,298,59), (349,116,581)]),
   (62807, [(181,60,301), (347,578,115)]),
   (64367, [(191,318,63), (337,112,561)]),
   (63883, [(193,64,321), (331,110,551)]),
   (62449, [(197,328,65), (317,528,105)]),
   (62287, [(199,66,331), (313,104,521)]),
   (65621, [(211,70,351), (311,518,103)]),
   (68461, [(223,74,371), (307,102,511)]),
   (66511, [(227,378,75), (293,488,97)]),
   (64807, [(229,76,381), (283,94,471)]),
   (65473, [(233,388,77), (281,468,93)]),
   (66203, [(239,398,79), (277,92,461)]),
   (65311, [(241,80,401), (271,90,451)]),
   (67519, [(251,418,83), (269,448,89)]),
   (67591, [(257,428,85), (263,438,87)])]

noncomputable def buildGroupPat (Lp : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (d, j1, j5) :: rest, acc =>
    forceNat (Nat.lor acc (pat6XK Lp d j1 j5)) fun acc' =>
      buildGroupPat Lp rest acc'

noncomputable def precomputeGroups (L : ℕ) : List (ℕ × List (ℕ × ℕ × ℕ)) → List (ℕ × ℕ)
  | [] => []
  | (D, g) :: rest =>
    forceNat (buildGroupPat (Nat.add L (Nat.mul 2 D)) g 0) fun pat =>
      (D, pat) :: precomputeGroups L rest

noncomputable def forcePatList {β : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → β) → β
  | [], k => k []
  | (d, pat) :: rest, k =>
    forceNat pat fun p' =>
      forcePatList rest fun r' => k ((d, p') :: r')

theorem forcePatList_eq {β : Type} (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → β) :
    forcePatList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, pat⟩
    simp [forcePatList, forceNat_eq, ih]

noncomputable def sievePre (b : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun e _ ih acc =>
      let acc' := Nat.lor acc (Nat.shiftRight e.2 (Nat.mul 2 (Nat.mod b e.1)))
      Bool.rec (brk (ih acc')) (brk (ih 0)) (Nat.beq acc' 0)) l

theorem sievePre_nil (b acc : ℕ) : sievePre b [] acc = acc := rfl

theorem sievePre_cons (b : ℕ) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (acc : ℕ) :
    sievePre b (e :: es) acc = sievePre b es (acc ||| (e.2 >>> (2 * Nat.mod b e.1))) := by
  show Bool.rec (motive := fun _ => ℕ)
      (brk (sievePre b es (Nat.lor acc (Nat.shiftRight e.2 (Nat.mul 2 (Nat.mod b e.1))))))
      (brk (sievePre b es 0))
      (Nat.beq (Nat.lor acc (Nat.shiftRight e.2 (Nat.mul 2 (Nat.mod b e.1)))) 0) = _
  unfold brk
  cases hb : Nat.beq (Nat.lor acc (Nat.shiftRight e.2 (Nat.mul 2 (Nat.mod b e.1)))) 0
  · rfl
  · have hz := Nat.eq_of_beq_eq_true hb
    change sievePre b es 0 = sievePre b es (Nat.lor acc (Nat.shiftRight e.2 (Nat.mul 2 (Nat.mod b e.1))))
    rw [hz]

def grpEntryOk (D : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  let (d, j1, j5) := e
  Nat.blt 4 d && Nat.ble d cutoff && Nat.beq (Nat.mod D d) 0 &&
  Nat.beq (Nat.mod j1 2) 0 && Nat.beq (Nat.mod j5 2) 1 &&
  Nat.blt j1 (2 * d) && Nat.blt j5 (2 * d) &&
  Nat.beq (Nat.mod (val6 0 j1) d) 0 && Nat.beq (Nat.mod (val6 0 j5) d) 0 &&
  Nat.beq (Nat.gcd d 6) 1

def grp562Valid : Bool :=
  grp562.all (fun (D, g) => Nat.blt 0 D && g.all (grpEntryOk D)) &&
  (smallPrimesList.filter fun p => Nat.ble 5 p).all fun p =>
    grp562.any fun (_, g) => g.any fun (d, _, _) => Nat.beq d p

theorem grp562_valid : grp562Valid = true := by decide +kernel

theorem buildGroupPat_testBit {Lp i : ℕ} (hi : i < Lp) (D : ℕ) (g : List (ℕ × ℕ × ℕ)) (acc : ℕ)
    (hg : g.all (grpEntryOk D) = true) :
    (buildGroupPat Lp g acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ e ∈ g, e.1 ∣ val6 0 i := by
  induction g generalizing acc with
  | nil => simp [buildGroupPat]
  | cons e rest ih =>
    rcases e with ⟨d, j1, j5⟩
    simp only [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨he, hrest⟩ := hg
    simp only [buildGroupPat, forceNat_eq]
    rw [ih _ hrest]
    simp only [grpEntryOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd4, _⟩, _⟩, hj1e⟩, hj5o⟩, hj1l⟩, hj5l⟩, hd1⟩, hd5⟩, hcop⟩ := he
    have hs : SeedOk d j1 j5 := ⟨hj1e, hj5o, hj1l, hj5l, Nat.dvd_of_mod_eq_zero hd1, Nat.dvd_of_mod_eq_zero hd5⟩
    have hpat : (pat6XK Lp d j1 j5).testBit i = true ↔ d ∣ val6 0 i := by
      rw [pat6XK_testBit (by omega) hj1l hj5l hi, seed_dvd_iff (by omega) hcop hs]
    change (acc ||| pat6XK Lp d j1 j5).testBit i = true ∨ _ ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, hpat]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem sievePre_precompute_testBit {L b j : ℕ} (hj : j < L)
    (gs : List (ℕ × List (ℕ × ℕ × ℕ))) (acc : ℕ)
    (hgs : gs.all (fun (D, g) => Nat.blt 0 D && g.all (grpEntryOk D)) = true) :
    (sievePre b (precomputeGroups L gs) acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ gr ∈ gs, ∃ e ∈ gr.2, e.1 ∣ val6 (6 * b) j := by
  induction gs generalizing acc with
  | nil => simp [precomputeGroups, sievePre_nil]
  | cons gr rest ih =>
    rcases gr with ⟨D, g⟩
    simp only [List.all_cons, Bool.and_eq_true] at hgs
    obtain ⟨⟨hD0, hg⟩, hrest⟩ := hgs
    simp only [Nat.blt_eq] at hD0
    simp only [precomputeGroups, forceNat_eq, sievePre_cons]
    rw [ih _ hrest]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
    have hbd : b % D < D := Nat.mod_lt b hD0
    have hlt : 2 * (b % D) + j < L + 2 * D := by omega
    have hbp : (buildGroupPat (Nat.add L (Nat.mul 2 D)) g 0).testBit (2 * Nat.mod b D + j) = true ↔
        ∃ e ∈ g, e.1 ∣ val6 0 (2 * (b % D) + j) := by
      change (buildGroupPat (L + 2 * D) g 0).testBit (2 * (b % D) + j) = true ↔ _
      rw [buildGroupPat_testBit hlt D g 0 hg]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    rw [hbp]
    have hdvd_shift : ∀ e ∈ g, e.1 ∣ val6 0 (2 * (b % D) + j) ↔ e.1 ∣ val6 (6 * b) j := by
      intro e he
      have hok := List.all_eq_true.mp hg e he
      rcases e with ⟨d, j1, j5⟩
      simp only [grpEntryOk, Bool.and_eq_true, Nat.beq_eq] at hok
      have hdD : d ∣ D := Nat.dvd_of_mod_eq_zero hok.1.1.1.1.1.1.1.2
      rw [val6_base]
      have hdiv : b = D * (b / D) + b % D := (Nat.div_add_mod b D).symm
      have heq : j + 2 * b = (2 * (b % D) + j) + 2 * (D * (b / D)) := by omega
      rw [heq, val6_add]
      have hd6 : d ∣ 6 * (D * (b / D)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdD _) _
      exact Nat.dvd_add_iff_left hd6
    have hex : (∃ e ∈ g, e.1 ∣ val6 0 (2 * (b % D) + j)) ↔ ∃ e ∈ g, e.1 ∣ val6 (6 * b) j :=
      exists_congr fun e => and_congr_right (hdvd_shift e)
    rw [hex]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

noncomputable def allBits (L : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 L) 1

noncomputable def blockSurv (b : ℕ) (ps : List (ℕ × ℕ)) (maskAll : ℕ) : ℕ :=
  forceNat (sievePre b ps 0) fun c =>
  let c0 := Bool.rec c (Nat.lor c 1) (Nat.beq b 0)
  Nat.xor (Nat.land c0 maskAll) maskAll

theorem val6_minFac_le_iff {b j : ℕ} (hv5 : 1 < val6 (6 * b) j) :
    (∃ gr ∈ grp562, ∃ e ∈ gr.2, e.1 ∣ val6 (6 * b) j) ↔ (val6 (6 * b) j).minFac ≤ cutoff := by
  have hvalid := grp562_valid
  simp only [grp562Valid, Bool.and_eq_true] at hvalid
  obtain ⟨hgs, hcov⟩ := hvalid
  have h2 : ¬ 2 ∣ val6 (6 * b) j := by
    intro hd; have := val6_mod2 (6 * b) j (by omega); have := Nat.mod_eq_zero_of_dvd hd; omega
  have h3 : ¬ 3 ∣ val6 (6 * b) j := by
    intro hd; have := val6_mod3 (6 * b) j (by omega); have := Nat.mod_eq_zero_of_dvd hd; omega
  constructor
  · rintro ⟨gr, hgr, e, he, hd⟩
    have hgr_ok := List.all_eq_true.mp hgs gr hgr
    simp only [Bool.and_eq_true] at hgr_ok
    have he_ok := List.all_eq_true.mp hgr_ok.2 e he
    rcases e with ⟨d, j1, j5⟩
    simp only [grpEntryOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at he_ok
    exact (Nat.minFac_le_of_dvd (by omega) hd).trans he_ok.1.1.1.1.1.1.1.1.2
  · intro hmf
    let p := (val6 (6 * b) j).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ val6 (6 * b) j := Nat.minFac_dvd _
    have hp5 : 5 ≤ p := by
      have h2le := hp.two_le
      by_contra hlt
      have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hcases with hp2 | hp3 | hp4
      · exact h2 (hp2 ▸ hpd)
      · exact h3 (hp3 ▸ hpd)
      · exact absurd (hp4 ▸ hp) (by decide)
    have hp_in : p ∈ smallPrimesList.filter fun x => Nat.ble 5 x := by
      simp only [List.mem_filter, Nat.ble_eq]
      exact ⟨prime_le_562_mem hp hmf, hp5⟩
    have hany := List.all_eq_true.mp hcov p hp_in
    simp only [List.any_eq_true, Nat.beq_eq] at hany
    rcases hany with ⟨gr, hgr, e, he, hdp⟩
    exact ⟨gr, hgr, e, he, hdp.symm ▸ hpd⟩

theorem blockSurv_testBit {b L j : ℕ} (hj : j < L) :
    (blockSurv b (precomputeGroups L grp562) (allBits L)).testBit j = true ↔
      cutoff < (val6 (6 * b) j).minFac := by
  have hvalid := grp562_valid
  simp only [grp562Valid, Bool.and_eq_true] at hvalid
  have hgs := hvalid.1
  unfold blockSurv allBits
  rw [forceNat_eq]
  change (((Bool.rec (sievePre b (precomputeGroups L grp562) 0)
    (sievePre b (precomputeGroups L grp562) 0 ||| 1) (Nat.beq b 0)) &&& (1 <<< L - 1)) ^^^ (1 <<< L - 1)).testBit j = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true, Bool.xor_true, Bool.not_eq_true', Bool.eq_false_iff]
  have hs := sievePre_precompute_testBit (L := L) (b := b) hj grp562 0 hgs
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hs
  have hcomp :
      (Bool.rec (motive := fun _ => ℕ) (sievePre b (precomputeGroups L grp562) 0)
        (sievePre b (precomputeGroups L grp562) 0 ||| 1) (Nat.beq b 0)).testBit j = true ↔
        (val6 (6 * b) j).minFac ≤ cutoff := by
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.beq_refl]
      rw [Nat.testBit_or, Bool.or_eq_true, hs]
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : (1 : ℕ).testBit 0 = true := by decide
        have hv1 : val6 (6 * 0) 0 = 1 := rfl
        rw [hv1, h1]; simp [cutoff]
      · have h1f : (1 : ℕ).testBit j = false := by
          cases j with
          | zero => exact absurd rfl hj0
          | succ k => simp [Nat.testBit_succ]
        rw [h1f]; simp only [Bool.false_eq_true, or_false]
        exact val6_minFac_le_iff (by unfold val6; omega)
    · have hbf : Nat.beq b 0 = false := by
        cases b with
        | zero => exact absurd rfl hb0
        | succ k => rfl
      rw [hbf]; dsimp only
      rw [hs]
      exact val6_minFac_le_iff (by unfold val6; omega)
  constructor
  · intro hne
    by_contra hle
    exact hne (hcomp.mpr (by omega))
  · intro hgt htr
    have := hcomp.mp htr
    omega

end TA31D
