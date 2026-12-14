import Mathlib

theorem Conjectures.Goldbach.LiuSmoothCfinite : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∀ W, Good W → ∀ X : ℝ, 0<X → ∀ n : ℕ, 0<n → {k : ℕ | R W X (k*n) ≠ 0}.Finite) := by
  dsimp only
  intro W hW X hX n hn
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport W) from hW.2.1).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (B * X))
  refine (Set.finite_Iio N).subset ?_
  intro k hk
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hw₁ : W (m / X) ≠ 0 := by
    intro he
    exact hm (by rw [he, mul_zero, zero_mul])
  have hw₂ : W (((k * n - m : ℕ) : ℝ) / X) ≠ 0 := by
    intro he
    exact hm (by rw [he, star_zero, mul_zero])
  have h₁ := (div_le_iff₀ hX).mp (hB (subset_tsupport W hw₁))
  have h₂ := (div_le_iff₀ hX).mp (hB (subset_tsupport W hw₂))
  have hkn : k ≤ m + (k * n - m) := by
    have := Nat.le_mul_of_pos_right k hn
    omega
  have hreal : (k : ℝ) ≤ (m : ℝ) + ((k * n - m : ℕ) : ℝ) := by exact_mod_cast hkn
  change k < N
  exact_mod_cast (show (k : ℝ) < N by linarith only [h₁, h₂, hreal, hN])
