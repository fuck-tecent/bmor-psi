import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

-- The order of 2 modulo c is c-1 = 2² · 661 · 1751653.
set_option maxHeartbeats 2000000 in
private theorem primeC : Nat.Prime 4631370533 := by
  apply lucas_primality _ 2
  · change (2 : ZMod 4631370533) ^ (4631370532 : ℕ) = 1
    reduce_mod_char
  intro q hq hd
  change q ∣ 2^2 * 661 * 1751653 at hd
  have hcases : q = 2 ∨ q = 661 ∨ q = 1751653 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 661)).mp h))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1751653)).mp h))
  rcases hcases with rfl | rfl | rfl
  · change (2 : ZMod 4631370533) ^ (2315685266 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (2 : ZMod 4631370533) ^ (7006612 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (2 : ZMod 4631370533) ^ (2644 : ℕ) ≠ 1
    reduce_mod_char
    decide

private theorem exactPower {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : p^k ∣ n) (h' : ¬ p^(k+1) ∣ n) : n.factorization p = k := by
  rw [hp.pow_dvd_iff_le_factorization hn] at h h'
  omega

-- Perfection would force σ(3^12) to divide 2n.
private theorem imperfect : ¬ Nat.Perfect 4106023457233447658687705665213797 := by
  intro h
  have he := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 4106023457233447658687705665213797)).mp h
  rw [show (4106023457233447658687705665213797 : ℕ) = 3^12 * 7726207532413659575922267317 by decide] at he
  rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^12) 7726207532413659575922267317),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)] at he
  have hs : (∑ i ∈ Finset.range (12+1), (3 : ℕ)^i) = 797161 := by decide
  rw [hs] at he
  exact (by decide : ¬ 797161 ∣ 2 * 4106023457233447658687705665213797) ⟨_, he.symm⟩


theorem Conjectures.OddPerfect.RedAbundancyDivisorDataObstruction : (by
  classical
  exact
    let a : ℕ := 37
    let b : ℕ := 67
    let c : ℕ := 4631370533
    let t : ℕ := 3^12*7^10*31^2
    let n := a^2*b^2*c*t
    let rad := t.primeFactors.prod id
    a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧ Odd n ∧
      (∀ q ∈ t.primeFactors, q<a) ∧ t.Coprime (a*b*c) ∧ IsSquare t ∧
      n.factorization a=2 ∧ n.factorization b=2 ∧ n.factorization c=1 ∧
      (a^2+a+1)*(b^2+b+1)*((c+1)/2) ∣ n ∧ rad=651 ∧
      c^5 < 2^7*a^2*b^2*t^7 ∧ 2^7*a^2*b^2*rad^14 < c^5 ∧ ¬ n.Perfect) := by
  intro a b c t n rad
  have ha : a.Prime := by decide
  have hb : b.Prime := by decide
  have hc : c.Prime := primeC
  have ht : t.primeFactors = {3, 7, 31} := by
    dsimp only [t]
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide)]
    decide
  have hr : rad = 651 := by
    unfold rad
    rw [ht]
    decide
  have hn : n ≠ 0 := by decide
  refine ⟨ha, hb, hc, by decide, by decide, ⟨2053011728616723829343852832606898, by decide⟩,
    ?_, by decide, ⟨379821393, by decide⟩,
    exactPower ha hn (by decide) (by decide), exactPower hb hn (by decide) (by decide),
    exactPower hc hn (by decide) (by decide), by decide, hr, by decide, ?_, ?_⟩
  · rw [ht]
    decide
  · rw [hr]
    decide
  · rw [show n = 4106023457233447658687705665213797 by decide]
    exact imperfect
