import Mathlib

private theorem qfcpp_key (N p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq1 : N < 3 * q) (hp1 : N < 3 * p) (hqN : q < N) :
    (q * (N - q)).factorization p = (if q = p then 1 else 0) + (if p + q = N then 1 else 0) := by
  have hq0 : 0 < N - q := by omega
  rw [Nat.factorization_mul hq.ne_zero hq0.ne', Finsupp.add_apply, hq.factorization,
    Finsupp.single_apply]
  have h2 : (N - q).factorization p = if p + q = N then 1 else 0 := by
    by_cases h : p + q = N
    · have : N - q = p := by omega
      rw [if_pos h, this, hp.factorization_self]
    · rw [if_neg h]
      apply Nat.factorization_eq_zero_of_not_dvd
      rintro ⟨k, hk⟩
      have hk2 : k < 2 := by
        by_contra hc
        have hc2 : 2 ≤ k := by omega
        have := Nat.mul_le_mul_left p hc2
        omega
      interval_cases k <;> omega
  rw [h2]

theorem Conjectures.Goldbach.QuadraticFieldsCentralPrivatePrimes :
by
  classical
  exact
    let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ ¬ p ∣ N)
    let D := fun N p : ℕ => p*(N-p)
    ∀ N : ℕ, 10 ≤ N → Even N →
      (∀ p ∈ C N, ∀ q ∈ C N,
        (Odd ((D N q).factorization p) ↔ (p = q ∨ p+q = N))) ∧
      ((¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = N) →
        (∀ T : Finset ℕ, T ⊆ C N → T.Nonempty → ¬ IsSquare (∏ p ∈ T, D N p)) ∧
        (∀ M : ℕ, 0 < M →
          (∀ q ∈ C N, ∀ p ∈ (D N q).primeFactors,
            Odd ((D N q).factorization p) → p ∣ M) →
          (∏ p ∈ C N, p) ∣ M)) := by
  classical
  intro C D N hN hev
  have mem : ∀ p, p ∈ C N → p.Prime ∧ p < N ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ ¬ p ∣ N := by
    intro p hp
    simp only [C, Finset.mem_filter, Finset.mem_range] at hp
    tauto
  have hD : ∀ q, D N q = q * (N - q) := fun q => rfl
  have hkey : ∀ p ∈ C N, ∀ q ∈ C N, (D N q).factorization p =
      (if q = p then 1 else 0) + (if p + q = N then 1 else 0) := by
    intro p hp q hq
    obtain ⟨hpp, hpl, hp1, hp2, hpn⟩ := mem p hp
    obtain ⟨hqp, hql, hq1, hq2, hqn⟩ := mem q hq
    rw [hD]
    exact qfcpp_key N p q hpp hqp hq1 hp1 hql
  have hDne : ∀ q ∈ C N, D N q ≠ 0 := by
    intro q hq
    obtain ⟨hqp, hql, hq1, hq2, hqn⟩ := mem q hq
    rw [hD]
    exact mul_ne_zero hqp.ne_zero (by omega)
  have part1 : ∀ p ∈ C N, ∀ q ∈ C N,
      (Odd ((D N q).factorization p) ↔ (p = q ∨ p + q = N)) := by
    intro p hp q hq
    obtain ⟨hpp, hpl, hp1, hp2, hpn⟩ := mem p hp
    rw [hkey p hp q hq]
    by_cases h1 : q = p
    · by_cases h2 : p + q = N
      · exact absurd ⟨2, by omega⟩ hpn
      · rw [if_pos h1, if_neg h2]
        simp [h1]
    · by_cases h2 : p + q = N
      · rw [if_neg h1, if_pos h2]
        simp [h2]
      · rw [if_neg h1, if_neg h2]
        simp
        exact ⟨fun h => h1 h.symm, h2⟩
  refine ⟨part1, fun hno => ⟨?_, ?_⟩⟩
  · rintro T hT ⟨p, hpT⟩ ⟨r, hr⟩
    have hp := hT hpT
    have hfac : (∏ q ∈ T, D N q).factorization p = ∑ q ∈ T, (D N q).factorization p := by
      rw [Nat.factorization_prod (fun q hq => hDne q (hT hq))]
      rw [Finset.sum_apply']
    have hsum : ∑ q ∈ T, (D N q).factorization p = 1 := by
      rw [Finset.sum_congr rfl (g := fun q => if q = p then 1 else 0)]
      · simp [hpT]
      · intro q hq
        rw [hkey p hp q (hT hq)]
        have : ¬ p + q = N := fun h =>
          hno ⟨p, q, (mem p hp).1, (mem q (hT hq)).1, h⟩
        simp [this]
    have hr0 : r ≠ 0 := by
      rintro rfl
      have : ∏ q ∈ T, D N q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => hDne q (hT hq))
      exact this (by simpa using hr)
    have h3 := congrArg (fun m => m.factorization p) hr
    simp only [Nat.factorization_mul hr0 hr0, Finsupp.add_apply] at h3
    rw [hfac, hsum] at h3
    omega
  · intro M hM h
    apply Finset.prod_primes_dvd M (fun a ha => (mem a ha).1.prime)
    intro q hq
    obtain ⟨hqp, hql, hq1, hq2, hqn⟩ := mem q hq
    apply h q hq q
    · rw [Nat.mem_primeFactors]
      exact ⟨hqp, by rw [hD]; exact dvd_mul_right _ _, hDne q hq⟩
    · exact (part1 q hq q hq).2 (Or.inl rfl)
