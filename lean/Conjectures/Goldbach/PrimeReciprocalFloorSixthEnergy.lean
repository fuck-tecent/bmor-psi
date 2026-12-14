import Mathlib
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Certificate

/-!
# Sixth energy of prime reciprocal floors

The proof reduces to six-tuples of distinct primes with almost equal sums
of reciprocals. If their fibres exceed every positive power of the scale,
the arithmetic grid construction produces a generic point on which no
auxiliary determinant can have arbitrarily small height per derivative.

To construct one, expand the six coordinates along a formal arc through
that point. Use all coefficients of the product of the six arcs truncated
at order m. For each low order, the leading coefficient relation among
the six factors permits a determinant-preserving correction. The corrected
low factors have no height cost. The high ones occur at most D / (m + 1)
times in weight D, while the change of variables gives an unbounded
harmonic gain as m grows.
-/

theorem Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (K X : ℕ) (P : Finset ℕ), 7 ≤ K → 65536 * K^10 ≤ X →
        (∀ r ∈ P, Nat.Prime r ∧ K < r ∧ r ≤ 2*K) →
        let B := P.image (fun r => 2*(X/r))
        let T := (Finset.univ : Finset (Fin 6 → ↥B))
        (((T.product T).filter (fun uv =>
          (∑ i : Fin 6, (uv.1 i : ℕ)) = ∑ i : Fin 6, (uv.2 i : ℕ))).card : ℝ)
             ≤ C*(K:ℝ)^ε*(P.card:ℝ)^6) := by
  exact ReciprocalFloor.frozen_of_distinct (ReciprocalFloor.distinct_of_packet
    (ReciprocalFloor.bound_of_family ReciprocalFloor.family_impossible))
