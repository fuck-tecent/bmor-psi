import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Prime-integrality obstruction for composite moduli

For a fixed integer `p`, the coefficient `f(q - 1)` of the power series solution of
`p·x = ∑ n, (-1)^n x^(p·n) (F + x^n)^(p·n)` is `∏ i ∈ Finset.range q, (1 + i·p) / q!` whenever
`q` is the smallest prime factor of `p`.  This file proves the arithmetic obstruction that makes
this coefficient non-integral when `p` is composite: if `p ≥ 2` is composite and `q` is its
smallest prime factor, then

* `q! ∤ ∏ i ∈ Finset.range q, (1 + i * p)` (every factor is `1` modulo `q`), and
* `q - 1 ≤ p - 2` (so the coefficient `f(q - 1)` is among the initial coefficients).

The file is independent of `FactorialRatio.lean`.
-/

namespace PrimeIntegralityObstruction

/-- If `q` is prime and divides no factor `f i` of a finite product, then `q` does not divide the
product. -/
private theorem not_dvd_prod_of_forall_not_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) {q : ℕ} (hq : q.Prime) :
    (∀ i ∈ s, ¬ q ∣ f i) → ¬ q ∣ ∏ i ∈ s, f i := by
  refine Finset.induction_on
    (motive := fun t => (∀ i ∈ t, ¬ q ∣ f i) → ¬ q ∣ ∏ i ∈ t, f i) s ?_ ?_
  · intro _
    simp [hq.not_dvd_one]
  · intro a s ha ih h
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) h2

/-- For every prime `q` and every natural number `p` divisible by `q`,
`q ∤ ∏ i ∈ Finset.range q, (1 + i * p)`. -/
theorem prime_not_dvd_prod_one_add_mul {p q : ℕ} (hq : q.Prime) (hdvd : q ∣ p) :
    ¬ q ∣ ∏ i ∈ Finset.range q, (1 + i * p) := by
  refine not_dvd_prod_of_forall_not_dvd (Finset.range q) (fun i => 1 + i * p) hq ?_
  intro i _ hdiv
  have hip : q ∣ i * p := dvd_mul_of_dvd_right hdvd i
  exact hq.not_dvd_one ((Nat.dvd_add_left hip).mp hdiv)

/-- For every prime `q` and every natural number `p` divisible by `q`,
`q! ∤ ∏ i ∈ Finset.range q, (1 + i * p)`. -/
theorem factorial_not_dvd_prod_one_add_mul {p q : ℕ} (hq : q.Prime) (hdvd : q ∣ p) :
    ¬ q.factorial ∣ ∏ i ∈ Finset.range q, (1 + i * p) := by
  intro h
  have hqfac : q ∣ q.factorial := hq.dvd_factorial.mpr le_rfl
  exact prime_not_dvd_prod_one_add_mul hq hdvd (dvd_trans hqfac h)

/-- For every composite `p ≥ 2` and every prime divisor `q` of `p`, `q - 1 ≤ p - 2`.
In particular this holds for the smallest prime factor of `p`. -/
theorem min_prime_factor_pred_le {p q : ℕ} (hp : 2 ≤ p) (hnp : ¬ p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p) : q - 1 ≤ p - 2 := by
  rcases hdvd with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    by_contra hk1
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk0 | hk1'
    · rw [hk0, mul_zero] at hk
      omega
    · rw [hk1', mul_one] at hk
      rw [← hk] at hq
      exact hnp hq
  have hqp : q * 2 ≤ q * k := Nat.mul_le_mul_left q hk2
  omega

/-- **Obstruction for composite moduli.**  For every composite `p ≥ 2`, if `q` is the smallest
prime factor of `p`, then `q! ∤ ∏ i ∈ Finset.range q, (1 + i * p)` and `q - 1 ≤ p - 2`. -/
theorem composite_obstruction {p : ℕ} (hp : 2 ≤ p) (hnp : ¬ p.Prime) :
    (¬ p.minFac.factorial ∣ ∏ i ∈ Finset.range p.minFac, (1 + i * p)) ∧ p.minFac - 1 ≤ p - 2 :=
  ⟨factorial_not_dvd_prod_one_add_mul (Nat.minFac_prime (by omega)) (Nat.minFac_dvd p),
    min_prime_factor_pred_le hp hnp (Nat.minFac_prime (by omega)) (Nat.minFac_dvd p)⟩

/-- `composite_obstruction` with the smallest prime factor named explicitly: for every
composite `p ≥ 2` and every `q : ℕ` with `q = p.minFac`, one has
`q! ∤ ∏ i ∈ Finset.range q, (1 + i * p)` and `q - 1 ≤ p - 2`. -/
theorem composite_obstruction_minFac {p q : ℕ} (hp : 2 ≤ p) (hnp : ¬ p.Prime)
    (hq : q = p.minFac) :
    (¬ q.factorial ∣ ∏ i ∈ Finset.range q, (1 + i * p)) ∧ q - 1 ≤ p - 2 := by
  subst hq
  exact composite_obstruction hp hnp

end PrimeIntegralityObstruction
