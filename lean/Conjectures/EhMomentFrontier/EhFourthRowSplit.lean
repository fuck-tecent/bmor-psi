import Mathlib

theorem Conjectures.EhMomentFrontier.EhFourthRowSplit : (by
  classical
  exact ∀ (s : Finset ℕ) (f : ℕ → ℝ), 0 < s.card →
    let A := (s.card:ℝ)
    let m := (∑ i ∈ s, f i ^ 2) / A
    (∑ i ∈ s, f i ^ 4) = A*m^2 + ∑ i ∈ s, (f i^2-m)^2) := by
  classical
  intro s f hcard
  dsimp only
  let A : ℝ := (s.card : ℝ)
  let m : ℝ := (∑ i ∈ s, f i ^ 2) / A
  change (∑ i ∈ s, f i ^ 4) = A * m ^ 2 + ∑ i ∈ s, (f i ^ 2 - m) ^ 2
  have hcardR : (0 : ℝ) < A := by
    dsimp only [A]
    exact_mod_cast hcard
  have hA : A ≠ 0 := ne_of_gt hcardR
  let X : ℝ := ∑ i ∈ s, f i ^ 4
  let Y : ℝ := ∑ i ∈ s, f i ^ 2
  have hm : A * m = Y := by
    dsimp only [m, Y]
    field_simp [hA]
  have hsum_m2 : (∑ i ∈ s, m ^ 2) = A * m ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hexpand : (∑ i ∈ s, (f i ^ 2 - m) ^ 2) = X - 2 * m * Y + A * m ^ 2 := by
    calc (∑ i ∈ s, (f i ^ 2 - m) ^ 2)
        = ∑ i ∈ s, (f i ^ 4 - 2 * m * f i ^ 2 + m ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = (∑ i ∈ s, f i ^ 4) - (∑ i ∈ s, 2 * m * f i ^ 2) + (∑ i ∈ s, m ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = X - (2 * m) * (∑ i ∈ s, f i ^ 2) + A * m ^ 2 := by
          dsimp only [X]
          rw [← Finset.mul_sum, hsum_m2]
      _ = X - 2 * m * Y + A * m ^ 2 := by
          dsimp only [Y]
  rw [hexpand]
  dsimp only [X]
  have h2 : 2 * (A * m ^ 2) = 2 * (m * Y) := by
    calc 2 * (A * m ^ 2) = 2 * ((A * m) * m) := by ring
      _ = 2 * (Y * m) := by rw [hm]
      _ = 2 * (m * Y) := by ring
  linarith
