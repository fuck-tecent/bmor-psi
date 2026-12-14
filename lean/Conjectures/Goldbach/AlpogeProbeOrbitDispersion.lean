import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitDispersion : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (2*(M 0*M 2-M 1^2) = ∑ a ∈ S, ∑ b ∈ S, ((a:ℝ)-b)^2*((N:ℝ)-a-b)^2)) := by
  intro N S u M
  have key : ∀ a b : ℕ, ((a:ℝ)-b)^2*((N:ℝ)-a-b)^2 = (u a)^2 - 2*(u a * u b) + (u b)^2 := by
    intro a b; simp only [u]; ring
  simp only [M]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => key a b))]
  simp only [pow_zero, pow_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
