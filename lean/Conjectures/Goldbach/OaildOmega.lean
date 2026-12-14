import Mathlib

theorem Conjectures.Goldbach.OaildOmega : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    ∀ m : ℕ, rough m → Ω m ≤ 3) := by
  intro rough Ω m hm
  obtain ⟨hm, hr⟩ := hm
  change m.primeFactorsList.length ≤ 3
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have bound (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) :
      m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl a (by simp)) (ih fun p h => hl p (by simp [h]))
  by_contra h
  apply (hr _ hp (Nat.minFac_dvd m)).not_ge
  calc
    m.minFac ^ 4 ≤ m.minFac ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ m.primeFactorsList.prod := bound _ fun p h =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
        (Nat.dvd_of_mem_primeFactorsList h)
    _ = m := Nat.prod_primeFactorsList (by omega)
