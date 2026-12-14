import Mathlib

theorem Conjectures.Goldbach.ExploreGoldbachSieveDefectPositivityCriterion : (letI := Classical.propDecidable;
∀ (N : ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℝ),
  8 ≤ N → (∀ n : ℕ, 0 ≤ w n) → 2 ≤ z₁ → z₁ < z₂ → (2 * (N : ℝ)) < z₂ ^ 2 →
  let A : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter (fun n : ℕ => Nat.Prime (2 * N - n));
  let S_w : Finset ℕ → ℝ → ℝ := fun B z =>
    ∑ n ∈ B.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z ≤ (r : ℝ)), w n;
  let P_mid : Finset ℕ := (Finset.Icc 2 (Nat.ceil z₂)).filter
    (fun p : ℕ => Nat.Prime p ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂);
  (∑ p ∈ P_mid, S_w (A.filter (fun n : ℕ => p ∣ n)) (p : ℝ)) < S_w A z₁ →
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = 2 * N) := by
  intro N w z₁ z₂ hN hw hz1 hz12 hz2
  intro A S_w P_mid hlt
  by_contra hno
  apply absurd hlt
  rw [not_lt]
  simp only [S_w]
  have hz2pos : 0 < z₂ := by linarith
  classical
  have hmaps : ∀ n ∈ A.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ)),
      Nat.minFac n ∈ P_mid := by
    intro n hn
    simp only [Finset.mem_filter, A, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hn2⟩, hpr⟩, hrough⟩ := hn
    have hn1' : n ≠ 1 := by omega
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime hn1'
    have hz1m : z₁ ≤ (Nat.minFac n : ℝ) := hrough _ hmp (Nat.minFac_dvd n)
    have hnp : ¬ n.Prime := by
      intro hp
      exact hno ⟨n, 2 * N - n, hp, hpr, by omega⟩
    have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hsq' : ((Nat.minFac n : ℝ)) ^ 2 < z₂ ^ 2 := by
      have : ((Nat.minFac n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
      have h2 : (n : ℝ) < 2 * (N : ℝ) := by
        have : n < 2 * N := by omega
        exact_mod_cast this
      push_cast at this
      linarith
    have hlt2 : (Nat.minFac n : ℝ) < z₂ := by
      by_contra hc
      push Not at hc
      nlinarith
    simp only [P_mid, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hmp.two_le, ?_⟩, hmp, hz1m, hlt2⟩
    exact Nat.le_ceil _ |> le_trans (by exact_mod_cast hlt2.le) |> fun h => by exact_mod_cast h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    obtain ⟨⟨hnA, hrough⟩, hmin⟩ := hn
    have hn1 : n ≠ 1 := by
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hnA
      omega
    refine ⟨⟨hnA, hmin ▸ Nat.minFac_dvd n⟩, ?_⟩
    intro r hr hrn
    have := Nat.minFac_le_of_dvd hr.two_le hrn
    rw [hmin] at this
    exact_mod_cast this
  · intro n _ _
    exact hw n
