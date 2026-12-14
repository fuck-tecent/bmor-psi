import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitRangeUpper : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (64*(M 0*M 2-M 1^2) ≤ M 0^2*(N:ℝ)^4)) := by
  classical
  intro N S u M
  let c : ℝ := (N : ℝ) ^ 2 / 8
  have hvar : M 0 * M 2 - M 1 ^ 2 =
      M 0 * (∑ x ∈ S, (u x - c) ^ 2) - (∑ x ∈ S, (u x - c)) ^ 2 := by
    have hM0 : M 0 = ∑ _x ∈ S, (1 : ℝ) := by dsimp only [M]; simp
    have hS1 : (∑ x ∈ S, (u x - c)) = M 1 - c * M 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [M]; simp [mul_comm]
    have hS2 : (∑ x ∈ S, (u x - c) ^ 2) = M 2 - 2 * c * M 1 + c ^ 2 * M 0 := by
      have hexp : ∀ x : ℕ, (u x - c) ^ 2 = (u x) ^ 2 - 2 * c * u x + c ^ 2 := fun x => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      dsimp only [M]; simp [mul_comm]
    rw [hS1, hS2]; ring
  have hbd : ∀ x ∈ S, (u x - c) ^ 2 ≤ (N : ℝ) ^ 4 / 64 := by
    intro x hx
    have hxN : 2 * x ≤ N := (Finset.mem_filter.mp hx).2.1
    have hu_nn : 0 ≤ u x := by
      dsimp only [u]
      have h1 : (x : ℝ) ≤ N := by exact_mod_cast (by omega : x ≤ N)
      exact mul_nonneg (Nat.cast_nonneg x) (by linarith)
    have hu_le : u x ≤ (N : ℝ) ^ 2 / 4 := by
      dsimp only [u]; nlinarith [sq_nonneg ((N : ℝ) / 2 - x)]
    dsimp only [c]
    nlinarith
  have hsum_le : (∑ x ∈ S, (u x - c) ^ 2) ≤ M 0 * ((N : ℝ) ^ 4 / 64) := by
    calc (∑ x ∈ S, (u x - c) ^ 2) ≤ ∑ _x ∈ S, ((N : ℝ) ^ 4 / 64) := Finset.sum_le_sum hbd
      _ = M 0 * ((N : ℝ) ^ 4 / 64) := by dsimp only [M]; simp
  have hM0_nn : 0 ≤ M 0 := by dsimp only [M]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hsq_nn : 0 ≤ (∑ x ∈ S, (u x - c)) ^ 2 := sq_nonneg _
  nlinarith
