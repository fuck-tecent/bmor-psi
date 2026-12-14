import Mathlib
import Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy.Energy

/-!
# Additive energy of reflected prime pairs

The single block Brun sieve is applied away from collisions of the four
roots. We keep the three exceptional fibres separate. The proof actually
holds without any restriction on the parity of the large integer.
-/

theorem Conjectures.Goldbach.AlpogeProbePairAdditiveEnergy : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let E := ∑ t ∈ Finset.range (2*N+1), (((S.filter fun x => x ≤ t ∧ t-x ∈ S).card:ℝ)^2)
    E*L^7 ≤ (N:ℝ)^3) := by
  classical
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 ProbeSieve.energy
  exact ⟨M, fun N hN _ => hM N hN⟩
