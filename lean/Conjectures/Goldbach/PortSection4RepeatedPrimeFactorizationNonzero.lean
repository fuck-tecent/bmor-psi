import Mathlib

theorem Conjectures.Goldbach.PortSection4RepeatedPrimeFactorizationNonzero : (by
  classical
  exact ∀ (z : ℝ) (m q : ℕ), m ≠ 0 →
    (q ∈ m.primeFactors.filter (fun (p : ℕ) => z < (p : ℝ) ∧ p ^ 2 ∣ m) ↔
      q.Prime ∧ z < (q : ℝ) ∧ 2 ≤ m.factorization q)) := by
  intro z m q hm
  constructor
  · intro h
    simp only [Finset.mem_filter] at h
    obtain ⟨hqmem, hz, hsq⟩ := h
    have hprime := Nat.prime_of_mem_primeFactors hqmem
    exact ⟨hprime, hz, (hprime.pow_dvd_iff_le_factorization hm).mp hsq⟩
  · rintro ⟨hprime, hz, hfac⟩
    have hsq : q ^ 2 ∣ m := (hprime.pow_dvd_iff_le_factorization hm).mpr hfac
    have hqdvd : q ∣ m := dvd_trans (dvd_pow_self q (by norm_num)) hsq
    simp only [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime, hqdvd, hm⟩, hz, hsq⟩
