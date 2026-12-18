import Conjectures.Erdos.P389

/-
Erdős 396. Mathematical proof by Elias, via the accepted P389 package.
Accepted dependency commit: b5dd3089115ef418b25331364d84f7f98b0e3d7e
Original source: https://conjectures.io/results/fcadfefc-1bc3-42d7-8ef2-a8f94fdc6cd5
Original source has no explicit license statement; no new license is asserted.
-/

theorem Conjectures.Erdos.P396 : (letI := Classical.propDecidable;
open Nat in
∀ k : ℕ, ∃ n : ℕ, descFactorial n (k + 1) ∣ centralBinom n) := by
  exact (carry396_of_input e396_carry_all).mp True.intro
