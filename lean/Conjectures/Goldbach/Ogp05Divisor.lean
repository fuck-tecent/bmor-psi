import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll
import Conjectures.Goldbach.Ogp05Divisor.DvCentral
import Conjectures.Goldbach.Ogp05Divisor.DvALarge
import Conjectures.Goldbach.Ogp05Divisor.DvAInvert
import Conjectures.Goldbach.Ogp05Divisor.DvSFinish

/- Equal divisor counts in a Gaussian disk. See OurGoldbachProofs,
   Two-point Elliott correlations and local limits in the Gaussian
   integers, section 11, revision 66d7489.

   Finite character orthogonality isolates equality of the odd parts.
   At low frequencies fix those parts by periodic truncation, then
   run a congruence recursion over the remaining primary primes.
   The resulting periodic densities approximate a cluster point at a
   quantitative rate. Squarefree pairs and a separate congruence class
   give strict bounds at both ends. The Dv05Aux modules contain the
   needed auxiliary estimates from our work on prime count differences. -/

theorem Conjectures.Goldbach.Ogp05Divisor : (by
  classical
  exact
    let τ := fun z : GaussianInt => Set.ncard {a : GaussianInt | a ∣ z}
    ∃ c K X₀ : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    let U := Real.log (Real.log X)
    let S := {z : GaussianInt | (Zsqrtd.norm z : ℝ) ≤ X ∧ z ≠ 0 ∧ z+1 ≠ 0}
    |((Set.ncard {z ∈ S | τ z = τ (z+1)} : ℝ)/S.ncard) - c/(2*Real.sqrt (Real.pi*U))| ≤ K/U^(5/8 : ℝ)) := by
  obtain ⟨c,hc,hc',hl⟩ := Dv05.central
  exact Dv05.finish (Dv05.invert hc hc' (Dv05.large Conjectures.Goldbach.Ogp05DiskAll) hl)
