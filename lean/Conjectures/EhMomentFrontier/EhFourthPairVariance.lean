import Mathlib

theorem Conjectures.EhMomentFrontier.EhFourthPairVariance : (by
  classical
  exact ∀ {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ), 0 < s.card →
    let A := (s.card:ℝ)
    let m := (∑ i ∈ s, f i ^ 2) / A
    (∑ i ∈ s, (f i^2-m)^2) =
      (∑ i ∈ s, ∑ j ∈ s, (f i^2-f j^2)^2) / (2*A)) := by
  classical
  intro α _ s f hcard
  dsimp only
  let A : ℝ := (s.card : ℝ)
  let m : ℝ := (∑ i ∈ s, f i ^ 2) / A
  change (∑ i ∈ s, (f i ^ 2 - m) ^ 2) =
    (∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - f j ^ 2) ^ 2) / (2 * A)
  have hcardR : (0 : ℝ) < A := by
    dsimp only [A]
    exact_mod_cast hcard
  have hA : A ≠ 0 := ne_of_gt hcardR
  let x : α → ℝ := fun i => f i ^ 2
  let X : ℝ := ∑ i ∈ s, f i ^ 4
  let Y : ℝ := ∑ i ∈ s, f i ^ 2
  have hYx : Y = ∑ i ∈ s, x i := by
    dsimp only [Y, x]
  have hm : A * m = Y := by
    dsimp only [m, Y]
    field_simp [hA]
  have hx2 : ∀ i, (x i) ^ 2 = f i ^ 4 := by
    intro i
    dsimp only [x]
    ring
  have hdouble : (∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - f j ^ 2) ^ 2) =
      2 * A * X - 2 * Y * Y := by
    have hnested : (∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - f j ^ 2) ^ 2) =
        ∑ i ∈ s, (A * (x i) ^ 2 + X - (2 * x i) * Y) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hstep : (∑ j ∈ s, (x i - x j) ^ 2) =
          (∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2 - 2 * x i * x j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have h1 : (∑ j ∈ s, (x i) ^ 2) = A * (x i) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ j ∈ s, (x j) ^ 2) = X := by
        dsimp only [X]
        apply Finset.sum_congr rfl
        intro j hj
        exact hx2 j
      have h3 : (∑ j ∈ s, 2 * x i * x j) = (2 * x i) * Y := by
        dsimp only [Y, x]
        rw [← Finset.mul_sum]
      calc (∑ j ∈ s, (x i - x j) ^ 2)
          = (∑ j ∈ s, ((x i) ^ 2 + (x j) ^ 2 - 2 * x i * x j)) := hstep
        _ = (∑ j ∈ s, (x i) ^ 2) + (∑ j ∈ s, (x j) ^ 2) -
              (∑ j ∈ s, 2 * x i * x j) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = A * (x i) ^ 2 + X - (2 * x i) * Y := by
            rw [h1, h2, h3]
    rw [hnested]
    have hAterm : (∑ i ∈ s, A * (x i) ^ 2) = A * X := by
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [X]
      apply Finset.sum_congr rfl
      intro i hi
      exact hx2 i
    have hBterm : (∑ i ∈ s, X) = A * X := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hCterm : (∑ i ∈ s, (2 * x i) * Y) = 2 * Y * Y := by
      rw [← Finset.sum_mul]
      have hxY : (∑ i ∈ s, 2 * x i) = 2 * Y := by
        dsimp only [Y, x]
        rw [← Finset.mul_sum]
      rw [hxY]
    calc (∑ i ∈ s, (A * (x i) ^ 2 + X - (2 * x i) * Y))
        = (∑ i ∈ s, A * (x i) ^ 2) + (∑ i ∈ s, X) -
            (∑ i ∈ s, (2 * x i) * Y) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = A * X + A * X - 2 * Y * Y := by
          rw [hAterm, hBterm, hCterm]
      _ = 2 * A * X - 2 * Y * Y := by ring
  have hleft : (∑ i ∈ s, (f i ^ 2 - m) ^ 2) = X - 2 * m * Y + A * m ^ 2 := by
    calc (∑ i ∈ s, (f i ^ 2 - m) ^ 2)
        = ∑ i ∈ s, (f i ^ 4 - 2 * m * f i ^ 2 + m ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = (∑ i ∈ s, f i ^ 4) - (∑ i ∈ s, 2 * m * f i ^ 2) + (∑ i ∈ s, m ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = X - (2 * m) * (∑ i ∈ s, f i ^ 2) + A * m ^ 2 := by
          dsimp only [X]
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = X - 2 * m * Y + A * m ^ 2 := by
          dsimp only [Y]
  rw [hleft, hdouble]
  rw [← hm]
  field_simp [hA]
  ring