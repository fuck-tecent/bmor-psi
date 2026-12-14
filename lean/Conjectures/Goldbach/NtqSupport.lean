import Mathlib

theorem Conjectures.Goldbach.NtqSupport : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    ∀ m : ℕ, 1 < m → (∀ p : ℕ, p.Prime → p ∣ m → m < p^6) → d m ≤ 4) := by
  intro d m hm h
  change m.primeFactorsList.length - 1 ≤ 4
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have bound (l : List ℕ) (hl : ∀ q ∈ l, m.minFac ≤ q) :
      m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl a (by simp)) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  by_contra bad
  apply (h _ hp (Nat.minFac_dvd m)).not_ge
  calc
    m.minFac ^ 6 ≤ m.minFac ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ m.primeFactorsList.prod := bound _ fun q hq =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
        (Nat.dvd_of_mem_primeFactorsList hq)
    _ = m := Nat.prod_primeFactorsList (by omega)
