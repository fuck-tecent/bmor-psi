import Mathlib
import Conjectures.Goldbach.MutualQuadraticSignSecondMoment

theorem Conjectures.Goldbach.RedAQuadraticSignLargeValueCount :
    (by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let χ : ℕ → ℕ → ℝ := fun p q =>
      if q ∣ p then 0 else
        if ∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q then 1 else -1
    let Q : ℕ → ℝ := fun N =>
      ∑ p ∈ Finset.range (N + 1),
        w p * w (N - p) * χ p (N - p)
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ δ<1 ∧ ∃ X₀ : ℕ, 4≤X₀ ∧
      ∀ X≥X₀, ∀ η : ℝ, 0<η →
        (((Finset.Ioc X (2*X)).filter (fun N =>
          4∣N ∧ (¬ ∃ k : ℕ, k^2=N) ∧ η*(X : ℝ) ≤ |Q N|)).card : ℝ) ≤
            C/(η^2)*Real.rpow (X : ℝ) (1-δ)) := by
  classical
  -- the verified second moment of the quadratic-sign sum (haor, 2026-12-09)
  intro w χ Q
  obtain ⟨C, δ, hC, hδ, hδ1, X₀, hX₀, h⟩ := Conjectures.Goldbach.MutualQuadraticSignSecondMoment
  refine ⟨C, δ, hC, hδ, hδ1, X₀, hX₀, fun X hX η hη => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpow : Real.rpow (X : ℝ) (3 - δ) = Real.rpow (X : ℝ) (1 - δ) * (X : ℝ) ^ 2 := by
    have h1 := Real.rpow_add hXpos (1 - δ) (2 : ℕ)
    rw [Real.rpow_natCast] at h1
    rw [show (3 - δ : ℝ) = (1 - δ) + 2 by ring]
    exact h1
  have hsub : ((Finset.Ioc X (2 * X)).filter (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
      (fun N => η * (X : ℝ) ≤ |Q N|) ⊆ (Finset.Ioc X (2 * X)).filter
      (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N)) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1.1, hi.1.2⟩
  have hnonneg : ∀ i ∈ (Finset.Ioc X (2 * X)).filter (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N)),
      i ∉ ((Finset.Ioc X (2 * X)).filter (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
        (fun N => η * (X : ℝ) ≤ |Q N|) → 0 ≤ (Q i) ^ 2 := fun i _ _ => sq_nonneg (Q i)
  have hsum : (∑ N ∈ ((Finset.Ioc X (2 * X)).filter (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
      (fun N => η * (X : ℝ) ≤ |Q N|), (Q N) ^ 2) ≤ C * Real.rpow (X : ℝ) (3 - δ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg) ?_
    -- the remaining sum is the one in the verified second moment; identify the two sums
    refine le_trans (le_of_eq ?_) (h X hX)
    refine Finset.sum_congr ?_ (fun N _ => by with_unfolding_all rfl)
    apply Finset.ext
    intro N
    simp only [Finset.mem_filter]
  have hcard : ((((Finset.Ioc X (2 * X)).filter (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
      (fun N => η * (X : ℝ) ≤ |Q N|)).card : ℝ) * (η * (X : ℝ)) ^ 2 ≤
      C * Real.rpow (X : ℝ) (3 - δ) := by
    calc (((((Finset.Ioc X (2 * X)).filter
              (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
              (fun N => η * (X : ℝ) ≤ |Q N|)).card : ℝ) * (η * (X : ℝ)) ^ 2)
        = ∑ N ∈ ((Finset.Ioc X (2 * X)).filter
            (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
            (fun N => η * (X : ℝ) ≤ |Q N|), (η * (X : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ N ∈ ((Finset.Ioc X (2 * X)).filter
            (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
            (fun N => η * (X : ℝ) ≤ |Q N|), (Q N) ^ 2 := by
        refine Finset.sum_le_sum (fun N hN => ?_)
        have hNmem := (Finset.mem_filter.mp hN).2
        have hle : (η * (X : ℝ)) ^ 2 ≤ |Q N| ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hη.le hXpos.le) hNmem 2
        rwa [sq_abs] at hle
      _ ≤ C * Real.rpow (X : ℝ) (3 - δ) := hsum
  have hkey : ((((Finset.Ioc X (2 * X)).filter
          (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
          (fun N => η * (X : ℝ) ≤ |Q N|)).card : ℝ) * η ^ 2 ≤
      C * Real.rpow (X : ℝ) (1 - δ) := by
    refine le_of_mul_le_mul_right (a := (X : ℝ) ^ 2) ?_ (sq_pos_of_pos hXpos)
    calc (((((Finset.Ioc X (2 * X)).filter
              (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
              (fun N => η * (X : ℝ) ≤ |Q N|)).card : ℝ) * η ^ 2) * (X : ℝ) ^ 2
        = ((((Finset.Ioc X (2 * X)).filter
              (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
              (fun N => η * (X : ℝ) ≤ |Q N|)).card : ℝ) * (η * (X : ℝ)) ^ 2 := by ring
      _ ≤ C * Real.rpow (X : ℝ) (3 - δ) := hcard
      _ = C * (Real.rpow (X : ℝ) (1 - δ) * (X : ℝ) ^ 2) := by rw [hpow]
      _ = C * Real.rpow (X : ℝ) (1 - δ) * (X : ℝ) ^ 2 := by ring
  have hsplit : ((Finset.Ioc X (2 * X)).filter
      (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N) ∧ η * (X : ℝ) ≤ |Q N|)) =
      ((Finset.Ioc X (2 * X)).filter (fun N => 4 ∣ N ∧ (¬ ∃ k : ℕ, k ^ 2 = N))).filter
        (fun N => η * (X : ℝ) ≤ |Q N|) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    tauto
  rw [hsplit, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hη)]
  exact hkey
