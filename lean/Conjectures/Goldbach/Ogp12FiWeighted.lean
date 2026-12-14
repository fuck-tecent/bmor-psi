import Mathlib
import Conjectures.Goldbach.Ogp12FiWeighted.TypeI
import Conjectures.Goldbach.Ogp12FiWeighted.EnergySaving

/- Based on Theorem A of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
   commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e, licensed under Apache-2.0. -/

open Conjectures.Goldbach.Ogp12FiWeighted_aux

theorem Conjectures.Goldbach.Ogp12FiWeighted : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1/8 → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    let a : ℕ := 1
    let b : ℕ := 1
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
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J)) := by
  intro θ J C _ _ hθ hθ'
  apply weighted_of_endpoint _ hθ hθ' J C
  intro ξ hξ hξ'
  exact endpoint_of_sums hξ.le hξ' (typeI_estimate hξ.le hξ')
    (second_estimate hξ.le hξ' (energy_saving hξ.le hξ'))
