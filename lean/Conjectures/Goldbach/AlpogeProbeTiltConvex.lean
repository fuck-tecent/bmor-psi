import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeTiltConvex : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℕ → ℝ), (∀ x, 0 ≤ w x) →
    let S := Finset.range (N+1)
    let c : ℕ → ℝ := fun x => w x*w (N-x)
    let Z : ℝ → ℝ := fun t => ∑ x ∈ S, c x*t^x
    (∀ s t : ℝ, Z (s*t)^2 ≤ Z (s^2)*Z (t^2))) := by
  classical
  dsimp only
  intro N w hw s t
  let S := Finset.range (N + 1)
  let c : ℕ → ℝ := fun x => w x * w (N - x)
  have hc_nonneg : ∀ x, 0 ≤ c x := fun x => mul_nonneg (hw x) (hw (N - x))
  have hL : ∑ x ∈ S, c x * (s * t) ^ x =
      ∑ x ∈ S, (Real.sqrt (c x) * s ^ x) * (Real.sqrt (c x) * t ^ x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow]
    have hs := Real.mul_self_sqrt (hc_nonneg x)
    linear_combination -(s ^ x * t ^ x) * hs
  have hR1 : ∑ x ∈ S, (Real.sqrt (c x) * s ^ x) ^ 2 = ∑ x ∈ S, c x * (s ^ 2) ^ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hc_nonneg x), ← pow_mul, ← pow_mul, mul_comm 2 x]
  have hR2 : ∑ x ∈ S, (Real.sqrt (c x) * t ^ x) ^ 2 = ∑ x ∈ S, c x * (t ^ 2) ^ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hc_nonneg x), ← pow_mul, ← pow_mul, mul_comm 2 x]
  rw [hL, ← hR1, ← hR2]
  exact Finset.sum_mul_sq_le_sq_mul_sq S _ _
