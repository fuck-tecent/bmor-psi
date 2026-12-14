import Mathlib
import Conjectures.Goldbach.Ogp12SmallWeighted.SwJoin

/- The uniform coefficient and energy inputs come from a-cold-bird,
   Ogp12SmallPrimes (73df20344). The weighted sums, including prime powers,
   use the decomposition of jaan1025, Ogp12DiagonalWeighted (23bd594d4).
   The logarithmic losses are absorbed before restoring the volume factor. -/
open Ogp12WeightedUniform

theorem Conjectures.Goldbach.Ogp12SmallWeighted : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1/8 → ∀ E : ℝ, 0 ≤ E → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    let a : ℕ := 1
    let F := fun u v : ℕ => a*u^2 + b*v^2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), (1 - (r p : ℝ)/p)/(1-1/(p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ)^2 * (((Finset.range q ×ˢ Finset.range q).filter (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => Real.pi*y/(2*Real.sqrt ((a : ℝ)*b))
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => ∑ z ∈ pairs y q c, ArithmeticFunction.vonMangoldt z.1 * ArithmeticFunction.vonMangoldt (F z.1 z.2.natAbs)
    let Q := Finset.Icc 1 ⌊X^θ⌋₊
    ∀ c : ℕ → ℕ,
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J) / Real.sqrt b) := by
  refine finish uniform_psi ?_
  intro θ hθ hθ'
  exact uniform_endpoint hθ hθ' (uniform_first hθ hθ' uniform_psi) (uniform_second hθ hθ')
