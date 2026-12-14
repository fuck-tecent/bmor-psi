import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitInjectivity : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (∀ a ∈ S, ∀ b ∈ S, a < b → (b-a:ℝ)^2 ≤ u b-u a)) := by
  classical
  intro N
  dsimp only
  intro a ha b hb hab
  have hb2 : 2 * b ≤ N := (Finset.mem_filter.mp hb).2.1
  have ha2 : 2 * a ≤ N := (Finset.mem_filter.mp ha).2.1
  have hab' : a ≤ b := le_of_lt hab
  have hN : (2 : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hb2
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab'
  have h3 : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by linarith
  have hprod : ((b : ℝ) - (a : ℝ)) * ((2 : ℝ) * (b : ℝ) - (N : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h3 (by linarith)
  nlinarith [hprod]
