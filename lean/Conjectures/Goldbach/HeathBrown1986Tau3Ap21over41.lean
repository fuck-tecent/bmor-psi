import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicFinal
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauPrincipal
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBExponents
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBLarge

/-!
# Distribution of the ternary divisor function up to level 21/41

We follow the grouping in D. R. Heath-Brown, *The divisor function d₃(n)
in arithmetic progressions*, Acta Arith. 47 (1986), 29–56, §§6–7.
For the long-variable estimate we combine the completion frequency with
the middle factor before applying Hölder. Swapping the two middle factors
in the collision count replaces ratios by products, which can be bounded
by grouping the products by their quotient and sign. The final saving
exponent is min(ε, 1/10) / 32.
-/

theorem Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41 : (letI := Classical.propDecidable;
let tau3 : ℕ → ℕ := fun n => ∑ d ∈ Nat.divisors n, (Nat.divisors d).card;
∀ (ε : ℝ), 0 < ε →
  ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
    ∀ (X q a : ℕ),
      2 ≤ X → 1 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ ((X : ℝ) ^ (((21 : ℝ) / 41) - ε)) →
      |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q), (tau3 n : ℝ)) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), (tau3 n : ℝ))| ≤
        C * ((X : ℝ) / (q : ℝ)) * ((X : ℝ) ^ (-δ))) := by
  exact Dwork.Tau.hb_transfer (Dwork.Tau.principal_of_cubic Dwork.Tau.cubic)
    Dwork.Tau.small Dwork.Tau.large_hb
