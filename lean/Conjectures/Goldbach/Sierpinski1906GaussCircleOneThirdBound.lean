import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.GaussCircleCubeRoot

open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

theorem Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N →
    |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) - Real.pi * (N : ℝ)| ≤
      C * ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
  classical
  obtain ⟨C, hC, h⟩ := abs_gaussCircleError_le_cubeRoot
  refine ⟨max C 5, lt_of_lt_of_le hC (le_max_left ..), ?_⟩
  intro N hN
  have hset : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} =
      (↑(gaussCircleFinset (N : ℝ)) : Set (ℤ × ℤ)) := by
    ext p
    change (_ : ℤ) ≤ _ ↔ p ∈ gaussCircleFinset _
    rw [mem_gaussCircleFinset]
    exact_mod_cast (Iff.rfl : p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ) ↔ _)
  have hcard : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) =
      gaussCircleCount (N : ℝ) := by
    change (Nat.card ↥({p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : Set _) : ℝ) = _
    rw [hset]
    simp [gaussCircleCount]
  rw [hcard]
  change |gaussCircleError (N : ℝ)| ≤ _
  by_cases h2 : 2 ≤ N
  · exact (h (by exact_mod_cast h2)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have h1 : N = 1 := by omega
    subst N
    have hsmall : |gaussCircleError (1 : ℝ)| ≤ 5 := by
      simpa using (abs_gaussCircleError_le (x := 1) le_rfl)
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using hsmall.trans (le_max_right C 5)
