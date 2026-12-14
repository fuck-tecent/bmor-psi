import Mathlib

/- Based on Theorem A and Corollary 5 of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
   c2efbcab55bc9a58e7d257318d7dfa0e8a12113e, Apache-2.0. -/

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux

noncomputable section

def FiPrimesBound : Prop := by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1 / 8 → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    let a : ℕ := 1
    let b : ℕ := 1
    let F := fun u v : ℕ => a * u ^ 2 + b * v ^ 2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q),
        (1 - (r p : ℝ) / p) / (1 - 1 / (p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ) ^ 2 *
        (((Finset.range q ×ˢ Finset.range q).filter
          (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
      let w := (a : ℝ) * u ^ 2 + b * v ^ 2
      if 3 ≤ w ∧ w ≤ y then 1 / (Real.log u * Real.log w) else 0) / 2
    let pairs := fun (y : ℝ) (q c : ℕ) =>
      (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
        (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) =>
      ((((pairs y q c).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (F z.1 z.2.natAbs))).image
        (fun z => F z.1 z.2.natAbs)).card : ℝ)
    let Q := Finset.Icc 1 ⌊X ^ θ⌋₊
    ∀ c : ℕ → ℕ,
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ) ^ C *
      |P (y q) q (c q) - H q (c q) * M (y q)|) ≤ K * X / (Real.log X ^ J)

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
