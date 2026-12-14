import Mathlib

theorem Conjectures.Goldbach.OaiDec12A03RadicalPos : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (n : ℕ), 0 < radical n) := by
  classical
  dsimp
  intro n
  exact Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)