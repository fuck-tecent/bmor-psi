import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Cuts.Refutec7972112dd9772922f94c0d8 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let A := fun b r i : ℕ => (r*b^(i+1)/n) % b
        ∃ p q : ℕ, N/10<p ∧ p<q ∧ p+q=n ∧ Nat.Prime p ∧ Nat.Prime q ∧
          (∀ i : ℕ, i+1<k → A 2 p i ≠ 1 ∨ A 2 p (i+1) ≠ 1) ∧
          (∀ i : ℕ, i+1<k/2 → A 3 q i ≠ 2 ∨ A 3 q (i+1) ≠ 2)) := by
  intro h
  obtain ⟨p, q, hp, hlt, hs, pp, pq, hb, _⟩ :=
    h 20 (by omega) 1572862 (by change 1048576 ≤ _; omega)
      (by change _ < 2097152; omega) ⟨786431, rfl⟩
  change 104857 < p at hp
  have h2 : ¬ 2 ∣ p := fun d => Nat.not_prime_of_dvd_of_lt d (by omega) (by omega) pp
  have h3 : ¬ 3 ∣ p := fun d => Nat.not_prime_of_dvd_of_lt d (by omega) (by omega) pp
  have hq : ¬ 3 ∣ q := fun d => Nat.not_prime_of_dvd_of_lt d (by omega) (by omega) pq
  have hm : p / 3 + q / 3 = 524286 := by omega
  have hn : p = 3 * (p / 3) + 2 := by omega
  have ho : p / 3 = 2 * (p / 6) + 1 := by
    by_contra hh
    apply h2
    exact ⟨3 * (p / 6) + 1, by omega⟩
  have hr : p = 6 * (p / 6) + 5 := by omega
  have ha : p * 524288 / 1572862 = 2 * (p / 6) + 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hc : p * 1048576 / 1572862 = 4 * (p / 6) + 3 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hd := hb 18 (by omega)
  change p * 524288 / 1572862 % 2 ≠ 1 ∨ p * 1048576 / 1572862 % 2 ≠ 1 at hd
  rw [ha, hc] at hd
  omega
