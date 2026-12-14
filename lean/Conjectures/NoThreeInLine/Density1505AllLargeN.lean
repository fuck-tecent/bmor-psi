import Mathlib
import Conjectures.NoThreeInLine.Density1505AllLargeN.Conclude
import Conjectures.NoThreeInLine.Density1505AllLargeN.Coverage

/- Prellberg, A discrete wavefront construction for the no-three-in-line
problem, arXiv 2612.12629v1. Adapted from cptdavijones, DensityGain,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d,
Apache 2.0. The scale, all dependent estimates, the certificate and
the final bound for arbitrary sufficiently large sides are changed.
Quick evaluates signed quantities as differences of natural numbers.
Bridge proves equivalence to the signed bounds. The certificate checks
971 tiles in the upper triangle with 110961 slope bins, using symmetry
for the other half of the board. -/

theorem Conjectures.NoThreeInLine.Density1505AllLargeN : (by
  classical
  exact
    let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) =>
      (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
          ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Finset (ℕ × ℕ), valid n S ∧ (3 / 2 + 1 / 200 : ℝ) * (n : ℝ) ≤ (S.card : ℝ)) := by
  exact Radial1505.Wavefront.from_cover Radial1505.Wavefront.Quick.every_root
