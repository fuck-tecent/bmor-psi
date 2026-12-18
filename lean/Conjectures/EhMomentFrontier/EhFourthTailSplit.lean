import Mathlib

theorem Conjectures.EhMomentFrontier.EhFourthTailSplit : (by
  classical
  exact ∀ {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ), 0 < s.card →
    let A : ℝ := s.card
    let m : ℝ := (∑ i ∈ s, f i ^ 2) / A
    (∑ i ∈ s, f i ^ 4) ≤ 2 * A * m ^ 2 +
      ∑ i ∈ s, if 2 * m < f i ^ 2 then f i ^ 4 else 0) := by
  classical
  intro α _ s f hcard
  dsimp only
  let A : ℝ := (s.card : ℝ)
  let S : ℝ := ∑ i ∈ s, f i ^ 2
  let m : ℝ := S / A
  change (∑ i ∈ s, f i ^ 4) ≤ 2 * A * m ^ 2 +
    ∑ i ∈ s, if 2 * m < f i ^ 2 then f i ^ 4 else 0
  have hcardR : (0 : ℝ) < A := by
    dsimp only [A]
    exact_mod_cast hcard
  have hA : A ≠ 0 := ne_of_gt hcardR
  have hSnn : 0 ≤ S := by
    dsimp only [S]
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (f i))
  have hm_nn : 0 ≤ m := by
    dsimp only [m]
    exact div_nonneg hSnn hcardR.le
  have hm : A * m = S := by
    dsimp only [m]
    field_simp [hA]
  have hpt : ∀ i ∈ s, f i ^ 4 ≤
      (if 2 * m < f i ^ 2 then f i ^ 4 else 0) + 2 * m * f i ^ 2 := by
    intro i hi
    by_cases h : 2 * m < f i ^ 2
    · simp only [if_pos h]
      have hxnn : 0 ≤ f i ^ 2 := sq_nonneg (f i)
      have hterm : 0 ≤ 2 * m * f i ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hm_nn) hxnn
      linarith
    · have hle : f i ^ 2 ≤ 2 * m := le_of_not_gt h
      have hxnn : 0 ≤ f i ^ 2 := sq_nonneg (f i)
      simp only [if_neg h, zero_add]
      have hsq : f i ^ 4 = (f i ^ 2) ^ 2 := by ring
      rw [hsq]
      have hprod : 0 ≤ f i ^ 2 * (2 * m - f i ^ 2) :=
        mul_nonneg hxnn (sub_nonneg.mpr hle)
      nlinarith
  calc (∑ i ∈ s, f i ^ 4)
      ≤ ∑ i ∈ s, ((if 2 * m < f i ^ 2 then f i ^ 4 else 0) + 2 * m * f i ^ 2) :=
        Finset.sum_le_sum hpt
    _ = (∑ i ∈ s, if 2 * m < f i ^ 2 then f i ^ 4 else 0) +
          2 * m * ∑ i ∈ s, f i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ i ∈ s, if 2 * m < f i ^ 2 then f i ^ 4 else 0) + 2 * A * m ^ 2 := by
        have h2 : 2 * m * (∑ i ∈ s, f i ^ 2) = 2 * A * m ^ 2 := by
          have hsum : (∑ i ∈ s, f i ^ 2) = S := rfl
          rw [hsum, ← hm]
          ring
        rw [h2]
    _ = 2 * A * m ^ 2 +
          ∑ i ∈ s, if 2 * m < f i ^ 2 then f i ^ 4 else 0 := by ring
