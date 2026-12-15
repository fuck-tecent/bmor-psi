import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders

/- Three fixed shifts. Uses the verified all-orders theorem of Vlado Vojdanovski and Codex. -/
theorem Conjectures.Goldbach.ChowlaLiouvilleThreePoint : (∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c →
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville (n + a) : ℝ) *
        (ArithmeticFunction.liouville (n + b) : ℝ) *
        (ArithmeticFunction.liouville (n + c) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0)) := by
  intro a b c hab hac hbc
  have hinj : Function.Injective (![a, b, c] : Fin 3 → ℕ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  simpa [Fin.prod_univ_three] using
    Conjectures.Goldbach.ChowlaLiouvilleAllOrders 3 (by decide) ![a, b, c] hinj
