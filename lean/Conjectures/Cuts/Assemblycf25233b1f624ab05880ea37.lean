import Mathlib
import Conjectures.Cuts.Cut52c479483b5aea1544c33838
import Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b
import Conjectures.Cuts.Task034e8e0f372f7536196a1f81

-- Auto-assembled from Conjectures.Cuts.Cut52c479483b5aea1544c33838 and 2 verified premises
theorem Conjectures.Cuts.Assemblycf25233b1f624ab05880ea37 : (∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 8000000000 ≤ n → |(∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - (n:ℝ)/Nat.totient q| ≤ (n:ℝ)/(840 * Real.log (n:ℝ))) :=
  Conjectures.Cuts.Cut52c479483b5aea1544c33838 Conjectures.Cuts.Taskbd41b4a60f50c301d8006d5b Conjectures.Cuts.Task034e8e0f372f7536196a1f81
