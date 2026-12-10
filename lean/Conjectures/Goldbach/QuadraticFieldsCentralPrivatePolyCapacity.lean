import Mathlib

theorem Conjectures.Goldbach.QuadraticFieldsCentralPrivatePolyCapacity : (by
  classical
  exact
    let C := fun N : ℕ => (Finset.range N).filter (fun p => p.Prime ∧ N<3*p ∧ 3*p<2*N ∧ ¬p∣N)
    let D := fun (N p : ℕ) => p*(N-p)
    ∀ N A M : ℕ, 10≤N → Even N → 0<M → M≤N^A →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) →
      ∀ T : Finset ℕ, T⊆C N →
        (∀ q ∈ T, ∀ p ∈ (D N q).primeFactors, Odd ((D N q).factorization p) → p∣M) →
          T.card≤2*A) := by
  classical
  dsimp only
  intro N A M hN _ hM hMle _ T hT hdiv
  have hq : ∀ q ∈ T, q.Prime ∧ N < 3*q ∧ q < N ∧ ¬ q ∣ N := by
    intro q hqT
    have := hT hqT
    simp only [Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.2.1, this.2.2.1, this.1, this.2.2.2.2⟩
  have hqM : ∀ q ∈ T, q ∣ M := by
    intro q hqT
    obtain ⟨hp, _, hlt, hnd⟩ := hq q hqT
    have hnd2 : ¬ q ∣ N - q := by
      intro h
      apply hnd
      have := dvd_add h (dvd_refl q)
      rwa [Nat.sub_add_cancel hlt.le] at this
    have hne : N - q ≠ 0 := by omega
    apply hdiv q hqT q
    · rw [Nat.mem_primeFactors]
      exact ⟨hp, dvd_mul_right _ _, mul_ne_zero hp.ne_zero hne⟩
    · rw [Nat.factorization_mul hp.ne_zero hne, Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd2]
      exact odd_one
  have hprod : (∏ q ∈ T, q) ∣ M :=
    Finset.prod_primes_dvd M (fun q hqT => (hq q hqT).1.prime) hqM
  have hprodle : (∏ q ∈ T, q) ≤ M := Nat.le_of_dvd hM hprod
  have hNq : ∀ q ∈ T, N ≤ q ^ 2 := by
    intro q hqT
    obtain ⟨_, h3, _, _⟩ := hq q hqT
    have : 4 ≤ q := by omega
    nlinarith
  have h1 : N ^ T.card ≤ ∏ q ∈ T, q ^ 2 := Finset.pow_card_le_prod T _ N hNq
  have h2 : (∏ q ∈ T, q ^ 2) = (∏ q ∈ T, q) ^ 2 := Finset.prod_pow T 2 id
  have h3 : N ^ T.card ≤ N ^ (2 * A) := by
    calc N ^ T.card ≤ (∏ q ∈ T, q) ^ 2 := h2 ▸ h1
      _ ≤ M ^ 2 := Nat.pow_le_pow_left hprodle 2
      _ ≤ (N ^ A) ^ 2 := Nat.pow_le_pow_left hMle 2
      _ = N ^ (2 * A) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by omega)).mp h3
