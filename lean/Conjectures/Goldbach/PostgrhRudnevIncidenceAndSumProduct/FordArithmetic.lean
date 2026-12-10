import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordDivisorWindows

/-! Counting a small cofactor and two primes in the lower bound for the diagonal divisor problem. -/

namespace Conjectures.Goldbach.Ford

open Finset

private theorem prime_not_dvd_small {p a T : ℕ} (ha : 0 < a) (haT : a ≤ T) (hpT : T < p) :
    ¬ p ∣ a := fun h => (Nat.le_of_dvd ha h).not_gt (lt_of_le_of_lt haT hpT)

private theorem recover_last_prime {a c q s T : ℕ}
    (hc : 0 < c) (hcT : c ≤ T) (hqT : T < q) (hq : q.Prime) (hs : s.Prime)
    (he : a*q = c*s) : q = s ∧ a = c := by
  have hdiv : q ∣ c*s := he ▸ dvd_mul_left q a
  have hqs := (hq.dvd_mul.mp hdiv).resolve_left (prime_not_dvd_small hc hcT hqT)
  have heq := (Nat.prime_dvd_prime_iff_eq hq hs).mp hqs
  subst s
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq.pos he⟩

private theorem recover_large_primes {a c p q r s T : ℕ}
    (hc : 0 < c) (hcT : c ≤ T) (hpT : T < p) (hqT : T < q)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : a*p*q = c*r*s) : a = c ∧ ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) := by
  have hdiv : p ∣ c*r*s := he ▸ dvd_mul_of_dvd_left (dvd_mul_left p a) q
  rw [Nat.mul_assoc] at hdiv
  have hprs := (hp.dvd_mul.mp hdiv).resolve_left (prime_not_dvd_small hc hcT hpT)
  rcases hp.dvd_mul.mp hprs with hpr | hps
  · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    subst r
    have hcanc : (a*q)*p = (c*s)*p := by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using he
    obtain ⟨hqs, hac⟩ := recover_last_prime hc hcT hqT hq hs
      (Nat.eq_of_mul_eq_mul_right hp.pos hcanc)
    exact ⟨hac, Or.inl ⟨rfl, hqs⟩⟩
  · have := (Nat.prime_dvd_prime_iff_eq hp hs).mp hps
    subst s
    have hcanc : (a*q)*p = (c*r)*p := by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using he
    obtain ⟨hqr, hac⟩ := recover_last_prime hc hcT hqT hq hr
      (Nat.eq_of_mul_eq_mul_right hp.pos hcanc)
    exact ⟨hac, Or.inr ⟨rfl, hqr⟩⟩

/-- A product from the three families has at most two representations, including equal primes. -/
theorem count_small_times_two_primes (T : ℕ) (A S : Finset ℕ) (P : ℕ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ T)
    (hP : ∀ a ∈ A, ∀ p ∈ P a, p.Prime ∧ T < p)
    (hB : ∀ a ∈ A, ∀ p ∈ P a, ∀ q ∈ B a p, q.Prime ∧ T < q)
    (hS : ∀ a ∈ A, ∀ p ∈ P a, ∀ q ∈ B a p, a*p*q ∈ S) :
    (∑ a ∈ A, ∑ p ∈ P a, (B a p).card) ≤ 2*S.card := by
  classical
  let F := A.sigma (fun a => (P a).sigma (B a))
  let code (z : Σ _ : ℕ, Σ _ : ℕ, ℕ) := (z.1*z.2.1*z.2.2, decide (z.2.1 ≤ z.2.2))
  have image_sub : F.image code ⊆ S ×ˢ (univ : Finset Bool) := by
    intro y hy
    obtain ⟨⟨a, p, q⟩, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨ha, hrest⟩ := mem_sigma.mp hz
    obtain ⟨hp, hq⟩ := mem_sigma.mp hrest
    exact mem_product.mpr ⟨hS a ha p hp q hq, mem_univ _⟩
  have inj : Set.InjOn code (F : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨a, p, q⟩ ha ⟨c, r, s⟩ hc hcode
    obtain ⟨ha, hpq⟩ := mem_sigma.mp ha
    obtain ⟨hp, hq⟩ := mem_sigma.mp hpq
    obtain ⟨hc, hrs⟩ := mem_sigma.mp hc
    obtain ⟨hr, hs⟩ := mem_sigma.mp hrs
    have he : a*p*q = c*r*s := congrArg Prod.fst hcode
    have ho : decide (p ≤ q) = decide (r ≤ s) := congrArg Prod.snd hcode
    obtain ⟨rfl, hpair⟩ := recover_large_primes (hA c hc).1 (hA c hc).2
      (hP a ha p hp).2 (hB a ha p hp q hq).2 (hP a ha p hp).1 (hB a ha p hp q hq).1
      (hP c hc r hr).1 (hB c hc r hr s hs).1 he
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have h : p = q := by
        by_cases hle : p ≤ q
        · have hge : q ≤ p := of_decide_eq_true (ho ▸ decide_eq_true hle)
          exact Nat.le_antisymm hle hge
        · have hge : q ≤ p := by omega
          simp [hle, hge] at ho
      subst q
      rfl
  calc
    _ = F.card := by simp [F]
    _ = (F.image code).card := (card_image_of_injOn inj).symm
    _ ≤ _ := card_le_card image_sub
    _ = _ := by simp [card_product, Nat.mul_comm]


/-- The integers counted by Ford's H(X, y, 2y), with the lower divisor endpoint open. -/
noncomputable def divisorInterval (X y : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun n => ∃ d ∈ Ioc y (2 * y), d ∣ n)

theorem mem_divisorInterval {n X y : ℕ} :
    n ∈ divisorInterval X y ↔ n ∈ Icc 1 X ∧ ∃ d ∈ Ioc y (2 * y), d ∣ n := by
  simp only [divisorInterval, mem_filter]

/-- Count prime pairs detected by a logarithmic divisor window on the small cofactor. -/
theorem diagonal_prime_witness_count {T y : ℕ} (hy : 0 < y)
    (A : Finset ℕ) (P : ℕ → Finset ℕ) (Q : ℕ → ℕ → Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ T)
    (hP : ∀ a ∈ A, ∀ p ∈ P a,
      p.Prime ∧ T < p ∧ Real.log ((y : ℝ) / p) ∈ divisorWindows a)
    (hQ : ∀ a ∈ A, ∀ p ∈ P a, ∀ q ∈ Q a p,
      q.Prime ∧ T < q ∧ a * p * q ≤ 4 * y ^ 2) :
    ∑ a ∈ A, ∑ p ∈ P a, (Q a p).card ≤ 2 * (divisorInterval (4 * y ^ 2) y).card := by
  apply count_small_times_two_primes T A _ P Q hA
    (fun a ha p hp => ⟨(hP a ha p hp).1, (hP a ha p hp).2.1⟩)
    (fun a ha p hp q hq => ⟨(hQ a ha p hp q hq).1, (hQ a ha p hp q hq).2.1⟩)
  intro a ha p hp q hq
  obtain ⟨pp, _, hw⟩ := hP a ha p hp
  obtain ⟨pq, _, hcap⟩ := hQ a ha p hp q hq
  obtain ⟨d, hd, hlow, hhigh⟩ := (log_quotient_mem_windows hy pp.pos).mp hw
  exact mem_divisorInterval.mpr
    ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (hA a ha).1 pp.pos) pq.pos, hcap⟩,
      d * p, mem_Ioc.mpr ⟨hlow, hhigh⟩,
      dvd_mul_of_dvd_left (mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) p) q⟩

end Conjectures.Goldbach.Ford
