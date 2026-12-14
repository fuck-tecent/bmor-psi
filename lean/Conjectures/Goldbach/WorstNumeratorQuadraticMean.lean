import Conjectures.Goldbach.WorstNumeratorQuadraticMean.FinalCount

/- The averages are uniform in the numerator choices and use the hard cutoff.
The zero-line input is supplied by Main. The argument selects one common
product box and counts records on its original fine grid.

Includes adaptations of Goldbach 19/8 by Tianbao Zhou, Lutong Zou, Kairui
Yang, Xu Miao and Tong Yang, 2026. CC BY 4.0, no warranty.
https://creativecommons.org/licenses/by/4.0/
https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891
Changes: relocated modules, hard truncation, rational sampling, common
divisor selection, counting on the original grid and new exponent bounds.
The earlier adaptations of community results retain their source notices. -/

theorem Conjectures.Goldbach.WorstNumeratorQuadraticMean : (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  exact Worst23.Target.of_large_values Worst23.large_values
