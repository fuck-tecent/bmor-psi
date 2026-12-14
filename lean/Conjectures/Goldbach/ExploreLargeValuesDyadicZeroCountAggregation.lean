import Mathlib

/- Aggregation over dyadic zero-detecting classes: the zero set sits in the union of the classes,
   the union has at most the sum of the class sizes, each class has at most K members, and there
   are at most (log T)^2 classes; the two spare powers of the logarithm are absorbed. -/

theorem Conjectures.Goldbach.ExploreLargeValuesDyadicZeroCountAggregation :
letI := Classical.propDecidable;
∀ (T σ B C₀ D : ℝ) (J : Finset ℕ) (Z : Finset ℕ) (Z_cls : ℕ → Finset ℕ),
  16 ≤ T → ((1 : ℝ) / 2) ≤ σ → σ < 1 → 0 < B → 0 ≤ C₀ → 0 ≤ D →
  (J.card : ℝ) ≤ (Real.log T) ^ 2 →
  Z ⊆ J.biUnion Z_cls →
  (∀ j ∈ J, ((Z_cls j).card : ℝ) ≤ C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) →
  (Z.card : ℝ) ≤ C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ (D + 2)) := by
  classical
  intro T σ B C₀ D J Z Z_cls hT hσ hσ1 hB hC₀ hD hcard hsub hcls
  have hT0 : (0 : ℝ) < T := by linarith
  have hL : (0 : ℝ) < Real.log T := Real.log_pos (by linarith)
  have hK : (0 : ℝ) ≤ C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D) :=
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_pos_of_pos hT0 _).le) (Real.rpow_pos_of_pos hL _).le
  have h1 : (Z.card : ℝ) ≤ ((∑ j ∈ J, (Z_cls j).card : ℕ) : ℝ) :=
    Nat.cast_le.2 (le_trans (Finset.card_le_card hsub)
      (@Finset.card_biUnion_le _ _ (fun a b => Classical.propDecidable (a = b)) J Z_cls))
  have hi : (Real.log T) ^ ((2 : ℕ) : ℝ) * (Real.log T) ^ D = (Real.log T) ^ (D + 2) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  calc (Z.card : ℝ) ≤ ((∑ j ∈ J, (Z_cls j).card : ℕ) : ℝ) := h1
    _ = ∑ j ∈ J, ((Z_cls j).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ j ∈ J, C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D) := Finset.sum_le_sum hcls
    _ = (J.card : ℝ) * (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log T) ^ 2 * (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) :=
        mul_le_mul_of_nonneg_right hcard hK
    _ = C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ (D + 2)) := by
        rw [← Real.rpow_natCast]
        have h2 : (Real.log T) ^ ((2 : ℕ) : ℝ) *
            (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) =
            C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ ((2 : ℕ) : ℝ) * (Real.log T) ^ D) := by ring
        rw [h2, hi]
