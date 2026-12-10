import Mathlib

theorem Conjectures.Goldbach.TmEighteenLargestProperDivisorCriterion :
by
    classical
    exact
      ∀ m : ℕ, 2 ≤ m →
        ∃ d : ℕ,
          1 ≤ d ∧ d < m ∧ d ∣ m ∧
          (∀ k : ℕ, d < k → k < m → ¬ (k ∣ m)) ∧
          (Nat.Prime m ↔ d = 1) ∧
          (decide (2 - (d : ℤ) ≤ 0 ∧ 0 ≤ (m : ℤ) + 2 - (d : ℤ)) = true ↔ ¬ Nat.Prime m) := by
  intro m hm
  classical
  have hne : ((Finset.Ico 1 m).filter (fun k => k ∣ m)).Nonempty :=
    ⟨1, by simp; omega⟩
  have hmem := Finset.max'_mem _ hne
  set d := ((Finset.Ico 1 m).filter (fun k => k ∣ m)).max' hne with hd
  have hle : ∀ k, k ∈ (Finset.Ico 1 m).filter (fun k => k ∣ m) → k ≤ d :=
    fun k hk => Finset.le_max' _ k hk
  simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
  obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
  have hmax : ∀ k : ℕ, d < k → k < m → ¬ (k ∣ m) := by
    intro k hk hkm hdv
    have := hle k (by simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hkm⟩, hdv⟩)
    omega
  have hprime : Nat.Prime m ↔ d = 1 := by
    rw [Nat.prime_def_lt']
    constructor
    · rintro ⟨_, h⟩
      by_contra hne1
      exact h d (by omega) h2 h3
    · intro h1'
      refine ⟨hm, fun k hk hkm hdv => ?_⟩
      have := hle k (by simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hkm⟩, hdv⟩)
      omega
  refine ⟨d, h1, h2, h3, hmax, hprime, ?_⟩
  rw [hprime]
  simp only [decide_eq_true_eq]
  omega
