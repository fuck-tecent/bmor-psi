import Mathlib

theorem Conjectures.Goldbach.PortSection4SieveIntegralNormalization : (by
  classical
  exact
    ∀ (quadratic : Bool) (N : ℕ) (z : ℝ),
      let primes := (Finset.range (⌊z⌋₊ + 1)).filter (fun q : ℕ =>
        q.Prime ∧ 3 ≤ q ∧ (q : ℝ) ≤ z)
      let euler : ℝ :=
        ∏ q ∈ primes.filter (fun q : ℕ => ¬ q ∣ N), (1 - 1 / ((q : ℝ) - 1))
      let weight : ℝ → ℝ := fun x => if quadratic then x * (1 - x) else 1 - x
      (if quadratic then ((N : ℝ) / 6) * euler else ((N : ℝ) / 2) * euler) =
        ((N : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, weight x) * euler) := by
  have tri : (∫ x : ℝ in (0 : ℝ)..1, 1 - x) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), integral_one, integral_id]
    norm_num
  have quad : (∫ x : ℝ in (0 : ℝ)..1, x * (1 - x)) = 1 / 6 := by
    simp only [mul_sub, mul_one, ← sq]
    rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x : ℝ => x ^ 2)
      (continuous_id.intervalIntegrable _ _)
      ((continuous_id.pow 2).intervalIntegrable _ _), integral_id, integral_pow]
    norm_num
  intro quadratic N z primes euler weight
  cases quadratic
  · change (N : ℝ) / 2 * euler = (N * ∫ x : ℝ in (0 : ℝ)..1, 1 - x) * euler
    rw [tri]
    ring
  · change (N : ℝ) / 6 * euler = (N * ∫ x : ℝ in (0 : ℝ)..1, x * (1 - x)) * euler
    rw [quad]
    ring
