import Conjectures.OddPerfect.RedASquareRepairDivisibilityCriterion

theorem Conjectures.OddPerfect.RepairDivisibilityAtAdmissiblePrimes : (by
  classical
  exact
    let σ := fun n : ℕ => n.divisors.sum id
    ∀ n r s : ℕ, 0<n → Odd n → 0<s → Odd s → r.Prime → Odd r → r∣n →
      s.Coprime n → σ n = 2*(n/r)*s →
      let b := ∏ q ∈ s.primeFactors, q^(2*((s.factorization q+1)/2))
      let R := ∏ q ∈ s.primeFactors.filter (fun q => Odd (s.factorization q)), q
      let R₀ := R / Nat.gcd R (σ b)
      ∀ z : ℕ, z.Prime → Odd z → z.Coprime (n*s) →
        ((b*z^2 ∣ σ (n*(b*z^2))) ↔ (z^2 ∣ σ b ∧ R₀ ∣ z^2+z+1))) := by
  intro σ n r s hn hon hs hos hr hor hrn hsn hσ b R R₀ z hz hoz hzc
  have base := Conjectures.OddPerfect.RedASquareRepairDivisibilityCriterion
    n r s z hn hon hs hos hr hor hz hoz hrn hsn hzc hσ
  have hR : 0 < R := by
    apply Finset.prod_pos
    intro q hq
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  apply base.trans
  apply and_congr_right
  intro _
  change R ∣ σ b * (z ^ 2 + z + 1) ↔ R / R.gcd (σ b) ∣ z ^ 2 + z + 1
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left R (σ b)) (Nat.gcd_pos_of_pos_left _ hR)]
  exact dvd_gcd_mul_iff_dvd_mul.symm
