import Conjectures.Goldbach.Ogp01Maass.Part6Sieve

open Finset Filter
namespace MaassReduction

def SmoothAP (N : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ W : ℕ → ℝ,
    (∀ n, 0 ≤ W n) ∧ (∀ n ∈ Icc 1 ⌊X⌋₊, ‖a n‖^2 ≤ W n) ∧
    (∀ n, W n ≤ ‖a n‖^2) ∧
    ∀ d : ℕ, 0 < d → d.Coprime N → (d:ℝ) ≤ X^(1/10000:ℝ) → ∀ u v : (ZMod d)ˣ,
      |(∑ n ∈ (Icc 1 ⌊2*X⌋₊).filter (fun n : ℕ => (n:ZMod d) = u.val), W n) -
       (∑ n ∈ (Icc 1 ⌊2*X⌋₊).filter (fun n : ℕ => (n:ZMod d) = v.val), W n)| ≤ X^(99/100:ℝ)

end MaassReduction
