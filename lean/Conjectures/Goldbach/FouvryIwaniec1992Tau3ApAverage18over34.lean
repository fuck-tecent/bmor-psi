import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanFinish
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyFinal

/-!
# The ternary divisor function on average over all moduli

The shell reduction follows the dispersion method of Bombieri, Friedlander
and Iwaniec, with the ternary divisor ranges of Fouvry, Kowalski and
Michel (arXiv:1304.3199, sections 6 and 7). In the middle range we work
directly with invariant integrals of row coordinates, a height interpolation
and a complementary divisor exchange. The long interval is bounded by
finite averages of translates, followed by finite Fourier inversion.
-/

theorem Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34 : (letI := Classical.propDecidable;
let tau3 : ℕ → ℕ := fun n => ∑ d ∈ Nat.divisors n, (Nat.divisors d).card;
∀ (A ε : ℝ) (a : ℤ), 0 < A → 0 < ε → a ≠ 0 →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X Q : ℕ),
      3 ≤ X → 1 ≤ Q →
      (Q : ℝ) ≤ ((X : ℝ) ^ (((1 : ℝ) / 2 + (1 : ℝ) / 34) - ε)) →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime a.natAbs q),
        |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((n : ℤ) - a) % (q : ℤ) = 0), (tau3 n : ℝ)) -
          (1 / (Nat.totient q : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q), (tau3 n : ℝ))|) ≤
        C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  exact Dwork.Tau.Mean.final_of_energy (fun _ ha => Dwork.Tau.Mean.energy_bound ha)
