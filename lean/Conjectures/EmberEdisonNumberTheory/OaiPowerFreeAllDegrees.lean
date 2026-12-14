import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPowerFreeAllDegrees.Main

/-
Adapted from OpenAI/math under Apache License 2.0.
Revision 0a7d702ba75db81ba09de7600adeefcd637588c1
OpenAI/math power-free values migration.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPowerFreeAllDegrees :
    (by
  classical
  exact ∀ f : Polynomial ℤ, Irreducible (f.map (Int.castRingHom ℚ)) →
    4 ≤ f.natDegree →
    let k := f.natDegree - 2
    let rho := fun q : ℕ =>
      ((Finset.range q).filter fun a : ℕ => (q : ℤ) ∣ f.eval (a : ℤ)).card
    (∀ p : ℕ, p.Prime → rho (p ^ k) < p ^ k) →
    let localFactor := fun p : Nat.Primes => 1 - (rho (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k
    let density := ∏' p : Nat.Primes, localFactor p
    let count := fun X : ℝ => (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ f.eval (n : ℤ))
    Multipliable localFactor ∧ 0 < density ∧
      Asymptotics.IsLittleO Filter.atTop (fun X : ℝ => ((count X).card : ℝ) - density * X)
        (fun X : ℝ => X)) := by
  exact fun f hirr hd hlocal => OAI.QuarticPowerFree.allDegrees f hirr hd hlocal
