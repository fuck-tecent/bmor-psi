import Mathlib

theorem Conjectures.Cuts.Refutea04da387d25b7c9a9f04c82b : ¬ (by
  classical
  exact
    let σ := fun n : ℕ => n.divisors.sum id
    ∀ n r s : ℕ, 0<n → Odd n → 0<s → Odd s → r.Prime → Odd r → r∣n →
      s.Coprime n → σ n = 2*(n/r)*s →
      let b := ∏ q ∈ s.primeFactors, q^(2*((s.factorization q+1)/2))
      let R := ∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q
      let R₀ := R / Nat.gcd R (σ b)
      (∀ z : ℕ, z.Prime → Odd z → z.Coprime (n*s) →
        (b*z^2 ∣ σ (n*(b*z^2))) ↔ (z^2 ∣ σ b ∧ R₀ ∣ z^2+z+1)) ∧
      let count := ((Finset.range R₀).filter (fun z => R₀ ∣ z^2+z+1)).card
      count = if ∃ q ∈ R₀.primeFactors, Nat.mod q 3=2 then 0 else 2^(R₀.primeFactors.erase 3).card) := by
  classical
  intro claim
  dsimp only at claim
  have hs : (5:ℕ).divisors.sum id = 2*(5/5)*3 := by decide
  have allz := (claim 5 5 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hs).1
  have bad := ((allz 0).mp (fun h => (Nat.not_prime_zero h).elim)).1
  have hb : (∏ q ∈ (3:ℕ).primeFactors, q^(2*(((3:ℕ).factorization q+1)/2))) = 9 := by
    rw [Nat.prime_three.primeFactors,Finset.prod_singleton,Nat.prime_three.factorization_self]
    decide
  rw [hb] at bad
  exact (by decide : ¬(0^2 ∣ (9:ℕ).divisors.sum id)) bad
