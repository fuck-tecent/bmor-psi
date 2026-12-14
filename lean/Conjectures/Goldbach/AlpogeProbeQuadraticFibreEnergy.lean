import Mathlib
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreEnd
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.SixRoots
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.SixSift

/-!
# Quadratic energy of reflected prime pairs

A difference of two values of the quadratic map splits into two linear
factors. After extracting the common divisor and interchanging the two
sets of coordinates if necessary, we work with short primitive directions.
The diagonal uses a two-root sieve and the other directions a six-root
sieve. Both estimates use the same single-block form of Brun's method.
-/

open ProbeSieve

theorem Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let u : ℕ → ℕ := fun x => x*(N-x)
    let T := (S ×ˢ S) ×ˢ (S ×ˢ S)
    let E := T.filter fun t => u t.1.1 + u t.1.2 = u t.2.1 + u t.2.2
    (E.card:ℝ)*L^3 ≤ (N:ℝ)^2) := by
  classical
  have hr := ray_bound_of six (@six_valid) (@six_sift)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (fibre_end hr)
  exact ⟨K, fun N hN _ => hK N hN⟩
