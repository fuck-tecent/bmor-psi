import Mathlib

theorem Conjectures.Goldbach.ExploreDyadicPrimePowerGoldbachMarkovExceptional : (letI := Classical.propDecidable;
∀ (X : ℕ) (c₀ C_pp : ℝ),
  16 ≤ X → 0 < c₀ → 0 ≤ C_pp →
  let evens : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun k : ℕ => 2 ∣ k);
  let R_pp : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.Icc 1 k,
      if ¬ (Nat.Prime m ∧ Nat.Prime (k - m)) then
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)
      else 0;
  (∑ k ∈ evens, R_pp k) ≤ C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) →
  ((evens.filter (fun k : ℕ => c₀ * (X : ℝ) ≤ R_pp k)).card : ℝ) ≤
    (C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2))) := by
  classical
  intro X c₀ C_pp hX hc₀ _ evens R htotal
  let large := @Finset.filter ℕ (fun k => c₀ * (X : ℝ) ≤ R k)
    (fun _ => Classical.propDecidable _) evens
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 0 < X by omega)
  have hn (k : ℕ) : 0 ≤ R k := by
    dsimp [R]
    exact Finset.sum_nonneg fun m _ => by
      split
      · exact mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg)
          (ArithmeticFunction.vonMangoldt_nonneg)
      · exact le_rfl
  have hlarge : (large.card : ℝ) * (c₀ * (X : ℝ)) ≤
      C_pp * ((X : ℝ) ^ (3 / 2 : ℝ)) := by
    calc
      _ = ∑ _k ∈ large, c₀ * (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ large, R k :=
        Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
      _ ≤ ∑ k ∈ evens, R k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => hn k)
      _ ≤ _ := htotal
  calc
    _ ≤ (C_pp * ((X : ℝ) ^ (3 / 2 : ℝ))) / (c₀ * (X : ℝ)) :=
      (le_div_iff₀ (mul_pos hc₀ hXpos)).2 hlarge
    _ = _ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hXpos, Real.rpow_one]
      field_simp [hc₀.ne', hXpos.ne'] <;> ring
