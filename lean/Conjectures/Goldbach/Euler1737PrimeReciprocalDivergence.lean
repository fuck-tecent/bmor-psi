import Mathlib

theorem Conjectures.Goldbach.Euler1737PrimeReciprocalDivergence : (letI := Classical.propDecidable;
∀ (M : ℝ), ∃ (N : ℕ),
  M < ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
  intro M
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n :=
    fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have hT := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp not_summable_one_div_on_primes
  obtain ⟨n, hn⟩ := (hT.eventually_gt_atTop M).exists
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  rw [Finset.sum_filter]
  calc ∑ i ∈ Finset.range n, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      ≤ ∑ i ∈ Finset.range (n + 1),
          Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hnn i)
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
    _ = ∑ i ∈ Finset.Icc 1 n, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
          omega
        · intro x hx hx'
          rcases Nat.eq_zero_or_pos x with rfl | hpos
          · simp [Nat.not_prime_zero]
          · exfalso
            apply hx'
            simp only [Finset.mem_range] at hx
            exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hp : i.Prime
        · simp [Set.indicator_apply, hp]
        · simp [Set.indicator_apply, hp]
