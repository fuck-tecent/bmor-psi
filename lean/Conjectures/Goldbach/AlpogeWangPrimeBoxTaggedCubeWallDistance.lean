import Mathlib

/-- Points of a tagged cube that are close to a wall: if every coordinate lies within `2h` of a
common interval of width at most `h`, then any two tagged coordinate sums over the same index set
differ by at most `5 * card * h`. -/
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxTaggedCubeWallDistance : (by
  classical
  exact
    ∀ (k : ℕ) (S : Finset (Fin k)) (l u x y : Fin k → ℝ) (h b : ℝ),
      0 ≤ h → (∀ i, l i ≤ u i ∧ u i - l i ≤ h) →
      (∀ i, x i ∈ Set.Icc (l i - 2*h) (u i + 2*h) ∧
             y i ∈ Set.Icc (l i - 2*h) (u i + 2*h)) →
      (∑ i ∈ S, y i) = b →
      |(∑ i ∈ S, x i) - b| ≤ 5*(S.card : ℝ)*h) := by
  classical
  intro k S l u x y h b hh hwidth hxy hb
  rw [← hb, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ S, |x i - y i| ≤ 5*h := by
    intro i _
    have hx := hxy i
    have hw := hwidth i
    rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hw.1, hw.2]
  calc |∑ i ∈ S, (x i - y i)| ≤ ∑ i ∈ S, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, 5*h := Finset.sum_le_sum hterm
    _ = 5*(S.card : ℝ)*h := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
