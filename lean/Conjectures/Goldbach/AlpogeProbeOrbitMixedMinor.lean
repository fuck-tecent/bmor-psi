import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitMixedMinor : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (∀ i j : ℕ, i ≤ j → M (i+1)*M j ≤ M i*M (j+1))) := by
  classical
  intro N S u M i j hij
  set k := j - i
  have hj : j = i + k := by omega
  have hdiff : 2 * (M i * M (j + 1) - M (i + 1) * M j) =
      ∑ x ∈ S, ∑ y ∈ S, (u x) ^ i * (u y) ^ i * ((u y) ^ k - (u x) ^ k) * (u y - u x) := by
    have hterm : ∀ x y : ℕ,
        (u x) ^ i * (u y) ^ i * ((u y) ^ k - (u x) ^ k) * (u y - u x) =
        (u x) ^ i * (u y) ^ (j + 1) + (u y) ^ i * (u x) ^ (j + 1) -
        (u x) ^ (i + 1) * (u y) ^ j - (u y) ^ (i + 1) * (u x) ^ j := by
      intro x y
      rw [hj]
      simp only [pow_add, pow_one]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ S, ∑ y ∈ S, (u x) ^ i * (u y) ^ (j + 1) = M i * M (j + 1) := by
      rw [Finset.sum_mul_sum]
    have h2 : ∑ x ∈ S, ∑ y ∈ S, (u y) ^ i * (u x) ^ (j + 1) = M i * M (j + 1) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    have h3 : ∑ x ∈ S, ∑ y ∈ S, (u x) ^ (i + 1) * (u y) ^ j = M (i + 1) * M j := by
      rw [Finset.sum_mul_sum]
    have h4 : ∑ x ∈ S, ∑ y ∈ S, (u y) ^ (i + 1) * (u x) ^ j = M (i + 1) * M j := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    rw [h1, h2, h3, h4]; ring
  have hnonneg : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (u x) ^ i * (u y) ^ i * ((u y) ^ k - (u x) ^ k) * (u y - u x) := by
    refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx hy
    have hux : 0 ≤ u x := by
      dsimp only [u]
      have h1 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have h2 : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show x ≤ N by omega)
      nlinarith
    have huy : 0 ≤ u y := by
      dsimp only [u]
      have h1 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      have h2 : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show y ≤ N by omega)
      nlinarith
    have hpow_nn : 0 ≤ (u x) ^ i * (u y) ^ i := mul_nonneg (pow_nonneg hux i) (pow_nonneg huy i)
    have hprod_nn : 0 ≤ ((u y) ^ k - (u x) ^ k) * (u y - u x) := by
      rcases le_total (u x) (u y) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hux hle k)) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ huy hle k)) (sub_nonpos.mpr hle)
    rw [mul_assoc]
    exact mul_nonneg hpow_nn hprod_nn
  linarith
