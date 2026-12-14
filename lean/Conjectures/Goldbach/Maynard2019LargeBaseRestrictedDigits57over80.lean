import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Finish
import Main
import Conjectures.Goldbach.GrhProgressionError

theorem Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80 : (letI := Classical.propDecidable;
∃ q₀ : ℕ, 16 ≤ q₀ ∧
  ∀ (q m : ℕ),
    q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m →
    m ≤ q →
    ∃ (c₁ c₂ X₀ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ (q : ℝ) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        (let cnt : ℝ :=
           ((((Finset.Icc 2 ⌊X⌋₊).filter
               (fun p : ℕ =>
                 p.Prime ∧
                 (∀ j : ℕ, q ^ j ≤ p → (p / (q ^ j)) % q < m))).card : ℝ));
         c₁ * (X ^ (Real.log (m : ℝ) / Real.log (q : ℝ))) / Real.log X ≤ cnt ∧
         cnt ≤ c₂ * (X ^ (Real.log (m : ℝ) / Real.log (q : ℝ))) / Real.log X)) := by
  obtain ⟨C,hC⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  exact LargeBaseDigits.finish (C:=C) hC
