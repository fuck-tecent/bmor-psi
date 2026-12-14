import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitHankelPositive : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (∀ (d : ℕ) (c : Fin d → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * M (i.val+j.val))) := by
  intro N
  dsimp only
  intro d c
  let S : Finset ℕ := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
  let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
  let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
  have hu : ∀ x ∈ S, 0 ≤ u x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨_, hx2, _, _⟩
    have hx2' : (2:ℝ) * (x:ℝ) ≤ (N:ℝ) := by exact_mod_cast hx2
    have hxnonneg : (0:ℝ) ≤ (x:ℝ) := by exact_mod_cast (Nat.zero_le x)
    have hNsub : (0:ℝ) ≤ (N:ℝ) - (x:ℝ) := by linarith
    exact mul_nonneg hxnonneg hNsub
  have hM : ∀ j, M j = ∑ x ∈ S, (u x)^j := by
    intro j
    rfl
  calc
    0 ≤ ∑ x ∈ S, (∑ i : Fin d, c i * (u x)^(i.val))^2 := by
      apply Finset.sum_nonneg
      intro x hx
      exact sq_nonneg _
    _ = ∑ i : Fin d, ∑ j : Fin d, c i * c j * M (i.val + j.val) := by
      rw [show (∑ x ∈ S, (∑ i : Fin d, c i * (u x)^(i.val))^2)
          = ∑ x ∈ S, ∑ i : Fin d, ∑ j : Fin d,
              (c i * (u x)^(i.val)) * (c j * (u x)^(j.val)) by
        apply Finset.sum_congr rfl
        intro x hx
        rw [sq, Finset.sum_mul_sum]]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hM]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [pow_add]
      ring