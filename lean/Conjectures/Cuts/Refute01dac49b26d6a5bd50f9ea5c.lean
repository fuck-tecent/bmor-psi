import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Bounds

/- Erdős 213. A paired logarithmic Jacobian argument for integral point sets.

   Normalize a pair of marked points to 0,1. Arbitrarily large sets would
   produce generic samples over varying quadratic fields. Ordered triangle
   ratios absorb the field discriminant term, and the parity of paired
   difference products pays the finite-place penalties. The strict gain
   in the cluster inequality then contradicts unbounded height.

   The arithmetic Jacobian criterion and height library are adapted from
   OpenAI math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
   For the elementary quadratic normalization see also the public proof
   of Erdős 212 and the sources acknowledged there. -/

theorem Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c : ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let noThree (S : Finset Plane) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
  a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a,b,c} : Set Plane);
let noFour (S : Finset Plane) := ∀ Q : Finset Plane, Q ⊆ S → Q.card = 4 →
  ¬ EuclideanGeometry.Cospherical (Q : Set Plane);
∀ n : ℕ, 4 ≤ n → ∃ S : Finset Plane, S.card = n ∧ noThree S ∧ noFour S ∧
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ m : ℕ, dist a b = (m : ℝ)
)) := by
  intro h
  apply RationalDistance.boundedPlane RationalDistance.jacobianCriterion
  intro N
  obtain ⟨S,card,line,circle,distances⟩ := h (N+4) (by omega)
  exact ⟨S,by omega,⟨line,circle,distances⟩⟩
