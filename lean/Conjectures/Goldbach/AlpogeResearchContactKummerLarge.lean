import Mathlib
import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerMain
import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerBrun
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Sieve
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Scale
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Recip
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Saving

theorem Conjectures.Goldbach.AlpogeResearchContactKummerLarge : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let B := S.filter fun x => N ≤ (Nat.gcd (x-1) (N-x+1))^2
    (B.card:ℝ)*L ≤ Real.sqrt N + ∑ d ∈ (N.divisors.filter fun d => N ≤ d^2), ((N/d:ℕ):ℝ)) := by
  exact KummerLarge.assemble (ProbeSieve.upper_of ProbeSieve.recip ProbeSieve.saving ProbeSieve.scale) @KummerLarge.kumBrun
