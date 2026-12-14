import Mathlib

theorem Conjectures.Goldbach.SynthB48Minkowski2dModularLatticeSplitting : (letI := Classical.propDecidable;
∀ (q : ℕ) (U V eps : ℝ),
  1 ≤ q → 0 < U → 0 < V → 0 < eps →
  ((4 * U * V > 4 * (q : ℝ)) ↔ (U * V > (q : ℝ))) ∧
  (4 * (Real.sqrt (q : ℝ) + eps) * (Real.sqrt (q : ℝ) + eps) > 4 * (q : ℝ)) ∧
  ((U * V > (q : ℝ)) → 2 * Real.sqrt (q : ℝ) < U + V)) := by
  intro q U V eps hq hU hV heps
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℕ) < q := by omega
    exact_mod_cast this
  have hsq : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hsq2 : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (le_of_lt hqpos)
  have hamgm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * Real.sqrt (x * y) ≤ x + y := by
    intro x y hx hy
    have hxy : (0 : ℝ) ≤ x * y := mul_nonneg hx hy
    have hsqxy : (Real.sqrt (x * y)) ^ 2 = x * y := Real.sq_sqrt hxy
    have hkey : (2 * Real.sqrt (x * y)) ^ 2 ≤ (x + y) ^ 2 := by
      have hdiff : (x + y) ^ 2 - (2 * Real.sqrt (x * y)) ^ 2 = (x - y) ^ 2 := by
        rw [mul_pow, hsqxy]; ring
      nlinarith [sq_nonneg (x - y)]
    have hnn : 0 ≤ 2 * Real.sqrt (x * y) := by positivity
    nlinarith [hkey, hnn]
  constructor
  · constructor <;> intro h <;> linarith
  constructor
  · nlinarith [hsq, hsq2, heps]
  · intro h
    have hqlt : Real.sqrt (q : ℝ) < Real.sqrt (U * V) :=
      Real.sqrt_lt_sqrt (le_of_lt hqpos) h
    have h1 := hamgm U V (le_of_lt hU) (le_of_lt hV)
    linarith
