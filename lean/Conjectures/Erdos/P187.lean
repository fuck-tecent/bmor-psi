import Conjectures.Erdos.P187.Final

namespace Conjectures.Erdos

theorem P187 : (
letI := Classical.propDecidable;
∃ c : ℕ → Bool, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ᶠ d : ℕ in Filter.atTop, ∀ a m : ℕ,
    (1 - δ) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
      ¬ ∃ b : Bool, ∀ i : ℕ, i < m → c (a + i * d) = b
) :=
  MultiScale187.proved_budget.elim MultiScale187.of_budget

end Conjectures.Erdos
