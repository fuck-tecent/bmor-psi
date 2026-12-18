import Mathlib

theorem Conjectures.Goldbach.Gs04FailureSizeBound : (by
  classical
  exact
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let G := fun m r : ℕ => ∀ u : ℕ, (u = 1 ∨ (u ∈ T m r ∧ 5 ≤ u)) →
      r ≤ 1 + ∏ s ∈ (T m r).erase u, (s+1)
    ∀ m : ℕ, 0 < m → ∀ r ∈ P m, ¬ G m r →
      (∏ s ∈ T m r,s) < r^2) := by
  classical
  intro P T G m _ r _ h
  unfold G at h
  obtain ⟨u, hu⟩ := not_forall.mp h
  have hf := lt_of_not_ge (not_imp.mp hu).2
  have hp : (∏ s ∈ (T m r).erase u, s) < r := by
    refine lt_of_le_of_lt ?_ hf
    exact le_trans (Finset.prod_le_prod' (fun s _ => Nat.le_succ s)) (Nat.le_add_left _ _)
  rw [pow_two]
  by_cases hm : u ∈ T m r
  · have hur : u < r := (Finset.mem_filter.mp hm).2
    rw [← Finset.mul_prod_erase _ (fun s => s) hm]
    exact Nat.mul_lt_mul_of_lt_of_lt hur hp
  · rw [Finset.erase_eq_of_notMem hm] at hp
    exact hp.trans_le (Nat.le_mul_of_pos_left _ (by omega))
