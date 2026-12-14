import Mathlib
import Conjectures.Erdos.P20
import Conjectures.Erdos.P535.FromSunflower

theorem Conjectures.Erdos.P535 : (letI := Classical.propDecidable;
open ArithmeticFunction in
open Filter Real in
open scoped omega Omega in
let f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k};
∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ)))) := by
  exact GcdSunflower.of_sunflower Conjectures.Erdos.P20
