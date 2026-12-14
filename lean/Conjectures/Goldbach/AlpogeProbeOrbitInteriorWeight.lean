import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitInteriorWeight : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    ((4*M 1 < (N:ℝ)^2*M 0) ↔ (∃ x ∈ S, 2*x < N))) := by
  classical
  intro N
  let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
  let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
  let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
  change (4*M 1 < (N:ℝ)^2*M 0) ↔ (∃ x ∈ S, 2*x < N)
  constructor
  · intro hlt
    by_contra hno
    have hno' : ∀ x ∈ S, ¬ 2*x < N := by
      intro x hx hxlt
      exact hno ⟨x, hx, hxlt⟩
    have hu : ∀ x ∈ S, u x = (N:ℝ)^2 / 4 := by
      intro x hx
      have hxle : 2*x ≤ N := (Finset.mem_filter.mp hx).2.1
      have hxnot : ¬ 2*x < N := hno' x hx
      have hxeq : 2*x = N := le_antisymm hxle (Nat.le_of_not_gt hxnot)
      have hxeqR : (2:ℝ)*(x:ℝ) = (N:ℝ) := by exact_mod_cast hxeq
      dsimp [u]
      nlinarith
    have hM1 : M 1 = ((N:ℝ)^2 / 4) * M 0 := by
      dsimp [M]
      simp only [pow_one, pow_zero]
      calc
        (∑ x ∈ S, u x) = ∑ x ∈ S, ((N:ℝ)^2 / 4) := by
          exact Finset.sum_congr rfl hu
        _ = ((N:ℝ)^2 / 4) * (∑ x ∈ S, (1:ℝ)) := by
          rw [Finset.mul_sum]
          simp
    nlinarith
  · rintro ⟨x, hx, hxlt⟩
    have hle : ∀ y ∈ S, 4 * u y ≤ (N:ℝ)^2 := by
      intro y hy
      have hy_le : 2*y ≤ N := (Finset.mem_filter.mp hy).2.1
      have hyR : (2:ℝ)*(y:ℝ) ≤ (N:ℝ) := by exact_mod_cast hy_le
      dsimp [u]
      nlinarith [sq_nonneg ((N:ℝ) - 2*(y:ℝ))]
    have hltone : 4 * u x < (N:ℝ)^2 := by
      have hxR : (2:ℝ)*(x:ℝ) < (N:ℝ) := by exact_mod_cast hxlt
      have hne : (N:ℝ) - 2*(x:ℝ) ≠ 0 := by linarith
      dsimp [u]
      nlinarith [sq_pos_of_ne_zero hne]
    have hsum : (∑ y ∈ S, 4 * u y) < ∑ y ∈ S, (N:ℝ)^2 := by
      exact Finset.sum_lt_sum hle ⟨x, hx, hltone⟩
    have hleft : (∑ y ∈ S, 4 * u y) = 4 * M 1 := by
      dsimp [M]
      simp only [pow_one]
      rw [Finset.mul_sum]
    have hright : (∑ y ∈ S, (N:ℝ)^2) = (N:ℝ)^2 * M 0 := by
      dsimp [M]
      simp only [pow_zero]
      rw [Finset.mul_sum]
      simp
    simpa [hleft, hright] using hsum