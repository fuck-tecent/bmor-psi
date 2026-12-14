import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic

namespace Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula

theorem character_sum_eq_counts (s : Finset ℕ) :
    (∑ d ∈ s, ZMod.χ₄ d) =
      (((s.filter (fun d => d % 4 = 1)).card : ℤ) -
        ((s.filter (fun d => d % 4 = 3)).card : ℤ)) := by
  classical
  have h (d : ℕ) : ZMod.χ₄ d =
      (if d % 4 = 1 then (1 : ℤ) else 0) - (if d % 4 = 3 then 1 else 0) := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  simp only [h, Finset.sum_sub_distrib]
  simp [← Finset.sum_filter]

end Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula
