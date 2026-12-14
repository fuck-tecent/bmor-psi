import Mathlib
import Main
import Conjectures.Goldbach.Ogp12DiagonalPrimes.Assembly

theorem Conjectures.Goldbach.Ogp12DiagonalPrimes : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1/8 → ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    let F := fun u v : ℕ => a*u^2 + b*v^2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), (1 - (r p : ℝ)/p)/(1-1/(p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ)^2 * (((Finset.range q ×ˢ Finset.range q).filter (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
      let w := (a : ℝ)*u^2+b*v^2
      if 3 ≤ w ∧ w ≤ y then 1/(Real.log u * Real.log w) else 0)/2
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => (((pairs y q c).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (F z.1 z.2.natAbs))).card : ℝ)/2
    let Q := Finset.Icc 1 ⌊X^θ⌋₊
    ∀ c : ℕ → ℕ,
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J)) := by
  intro θ J C _ _ hθ hθ' a b ha hb hab
  exact Conjectures.Goldbach.Ogp12DiagonalPrimes_aux.prime_weighted ha hb hab hθ hθ' J C
