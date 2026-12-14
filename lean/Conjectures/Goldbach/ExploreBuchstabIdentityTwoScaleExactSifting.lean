import Mathlib

theorem Conjectures.Goldbach.ExploreBuchstabIdentityTwoScaleExactSifting : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℝ),
  (∀ n ∈ A, 2 ≤ n) → 2 ≤ z₁ → z₁ < z₂ →
  let S_w : Finset ℕ → ℝ → ℝ := fun B z =>
    ∑ n ∈ B.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z ≤ (r : ℝ)), w n;
  let P_mid : Finset ℕ := (Finset.Icc 2 (Nat.ceil z₂)).filter
    (fun p : ℕ => Nat.Prime p ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂);
  S_w A z₂ = S_w A z₁ - ∑ p ∈ P_mid, S_w (A.filter (fun n : ℕ => p ∣ n)) (p : ℝ)) := by
  intro A w z₁ z₂ hA hz₁ hz₁₂ S_w P_mid
  simp only [S_w, Finset.filter_filter, Finset.sum_filter, ← ite_and]
  rw [Finset.sum_comm, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 := hA n hn
  by_cases h2 : ∀ r : ℕ, Nat.Prime r → r ∣ n → z₂ ≤ (r : ℝ)
  · have h1 : ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ) := fun r hr hrn => by
      linarith [h2 r hr hrn]
    rw [if_pos h2, if_pos h1, Finset.sum_eq_zero, add_zero]
    intro p hp
    simp only [P_mid, Finset.mem_filter] at hp
    rw [if_neg]
    rintro ⟨hpn, _⟩
    linarith [h2 p hp.2.1 hpn, hp.2.2.2]
  · by_cases h1 : ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ)
    · have hn1 : n ≠ 1 := by omega
      have hp0 : (n.minFac).Prime := Nat.minFac_prime hn1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin : ∀ r : ℕ, Nat.Prime r → r ∣ n → n.minFac ≤ r := fun r hr hrn =>
        Nat.minFac_le_of_dvd hr.two_le hrn
      have h2' := h2
      push Not at h2'
      obtain ⟨r, hr, hrn, hrz⟩ := h2'
      have hlt : (n.minFac : ℝ) < z₂ :=
        lt_of_le_of_lt (by exact_mod_cast hmin r hr hrn) hrz
      have hceil : n.minFac ≤ ⌈z₂⌉₊ := by
        have := Nat.le_ceil z₂
        exact_mod_cast hlt.le.trans this
      have hmem : n.minFac ∈ P_mid := by
        simp only [P_mid, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp0.two_le, hceil⟩, hp0, h1 _ hp0 hdvd, hlt⟩
      rw [if_neg h2, if_pos h1, zero_add, Finset.sum_eq_single n.minFac]
      · rw [if_pos ⟨hdvd, fun r hr hrn => by exact_mod_cast hmin r hr hrn⟩]
      · intro p hp hne
        simp only [P_mid, Finset.mem_filter] at hp
        rw [if_neg]
        rintro ⟨hpn, hR⟩
        have hle1 : (p : ℝ) ≤ n.minFac := hR _ hp0 hdvd
        have hle2 : n.minFac ≤ p := hmin p hp.2.1 hpn
        exact hne (le_antisymm (by exact_mod_cast hle1) hle2)
      · intro h; exact absurd hmem h
    · rw [if_neg h2, if_neg h1, zero_add, Finset.sum_eq_zero]
      intro p hp
      simp only [P_mid, Finset.mem_filter] at hp
      rw [if_neg]
      rintro ⟨_, hR⟩
      exact h1 fun r hr hrn => le_trans hp.2.2.1 (hR r hr hrn)
