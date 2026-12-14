import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicFinal
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauPrincipal
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Large
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTransfer

/-!
A sharp cutoff estimate for the ternary divisor function in progressions.
The decomposition is based on D. R. Heath-Brown, The divisor function
d₃(n) in arithmetic progressions, Acta Arith. 47 (1986), 29–56.
https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf

For the nonzero twists at prime moduli, we use a rank-six connection,
direct sums over the conjugate characters and integral even moments.
The files containing adaptations of earlier work identify the source.
For higher prime powers we use quadratic differencing at stationary
points. The three estimates on boxes are combined in TauTransfer.
-/

theorem Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115 : (letI := Classical.propDecidable;
let tau3 : ℕ → ℕ := fun n => ∑ d ∈ Nat.divisors n, (Nat.divisors d).card;
∀ (ε : ℝ), 0 < ε →
  ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
    ∀ (X q a : ℕ),
      2 ≤ X → 1 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ ((X : ℝ) ^ (((58 : ℝ) / 115) - ε)) →
      |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q), (tau3 n : ℝ)) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), (tau3 n : ℝ))| ≤
        C * ((X : ℝ) / (q : ℝ)) * ((X : ℝ) ^ (-δ))) := by
  intro _ ε hε
  obtain ⟨δ,C,hδ,hC,H⟩ := Dwork.Tau.tau3_of_boxes
    (Dwork.Tau.principal_of_cubic Dwork.Tau.cubic) Dwork.Tau.large ε hε
  refine ⟨δ,C,hδ,hC,?_⟩
  intro X q a hX hq ha hqX
  rw [Finset.filter_congr_decidable (Finset.Icc 1 X) (fun n : ℕ => n % q = a % q) _,
      Finset.filter_congr_decidable (Finset.Icc 1 X) (fun n : ℕ => Nat.Coprime n q) _]
  exact H X q a hX hq ha hqX
