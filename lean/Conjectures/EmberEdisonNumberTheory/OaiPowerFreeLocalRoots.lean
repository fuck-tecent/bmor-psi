import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPowerFreeLocalRoots.Sieve

/-
Adapted from OpenAI/math under Apache License 2.0.
Revision 0a7d702ba75db81ba09de7600adeefcd637588c1
OpenAI/math power-free values migration.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPowerFreeLocalRoots :
    (by
  classical
  exact
    let rho := fun (f : Polynomial ℤ) (q : ℕ) =>
      ((Finset.range q).filter fun a : ℕ => (q : ℤ) ∣ f.eval (a : ℤ)).card
    (∀ (f : Polynomial ℤ) (p k : ℕ), f.natDegree ≠ 0 → p.Prime → k ≠ 0 →
      (¬ (p : ℤ) ∣ f.resultant f.derivative) → rho f (p ^ k) ≤ f.natDegree) ∧
    (∀ (f : Polynomial ℤ) (q N : ℕ), 0 < q →
      (Nat.count (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)) N : ℝ) ≤
        (rho f q : ℝ) * ((N : ℝ) / q + 1))) := by
  refine ⟨?_, ?_⟩
  · intro f p k hdeg hp hk hgood
    exact OAI.QuarticPowerFree.rho_prime_pow_le_degree f hdeg hp hk hgood
  · intro f q N hq
    exact OAI.QuarticPowerFree.count_roots_le f hq N
