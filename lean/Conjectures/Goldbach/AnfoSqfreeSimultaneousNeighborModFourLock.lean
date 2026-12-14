import Mathlib

private lemma mod_four_ne_zero_of_squarefree {n : ℕ} (h : Squarefree n) : n % 4 ≠ 0 := by
  intro hmod
  have h22 : 2 * 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have hu : IsUnit (2 : ℕ) := h 2 h22
  exact absurd (Nat.isUnit_iff.mp hu) (by decide)

private lemma odd_of_prime_ge_three {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : p % 2 = 1 := by
  rcases Nat.even_or_odd p with he | ho
  · have h2 : 2 ∣ p := even_iff_two_dvd.mp he
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
    omega
  · exact Nat.odd_iff.mp ho

theorem Conjectures.Goldbach.AnfoSqfreeSimultaneousNeighborModFourLock : (by
  classical
  exact
    (∀ p : ℕ, p.Prime → 3 ≤ p → ¬ (Squarefree (p - 1) ∧ Squarefree (p + 1))) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → 3 ≤ q →
      Squarefree (p - 1) → Squarefree (q - 1) → (p + q) % 4 = 2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → 3 ≤ q →
      Squarefree ((p - 1) / 2) → Squarefree ((p + 1) / 2) →
      Squarefree ((q - 1) / 2) → Squarefree ((q + 1) / 2) → (p + q) % 8 ≠ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h3 ⟨hs1, hs2⟩
    have hodd := odd_of_prime_ge_three hp h3
    have h1 := mod_four_ne_zero_of_squarefree hs1
    have h2 := mod_four_ne_zero_of_squarefree hs2
    omega
  · intro p q hp hq hp3 hq3 hsp hsq
    have hop := odd_of_prime_ge_three hp hp3
    have hoq := odd_of_prime_ge_three hq hq3
    have hnp := mod_four_ne_zero_of_squarefree hsp
    have hnq := mod_four_ne_zero_of_squarefree hsq
    omega
  · intro p q hp hq hp3 hq3 hsp1 hsp2 hsq1 hsq2
    have hop := odd_of_prime_ge_three hp hp3
    have hoq := odd_of_prime_ge_three hq hq3
    have hnp1 := mod_four_ne_zero_of_squarefree hsp1
    have hnp2 := mod_four_ne_zero_of_squarefree hsp2
    have hnq1 := mod_four_ne_zero_of_squarefree hsq1
    have hnq2 := mod_four_ne_zero_of_squarefree hsq2
    omega
