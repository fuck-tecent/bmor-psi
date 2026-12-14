import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPowerFreeHighDegreeTail.HighDegree

/-
Adapted from OpenAI/math under Apache License 2.0.
Revision 0a7d702ba75db81ba09de7600adeefcd637588c1
OpenAI/math power-free values migration.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPowerFreeHighDegreeTail :
    (by
  classical
  exact ∀ f : Polynomial ℤ, f.IsPrimitive →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    9 ≤ f.natDegree →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Ioc N (2 * N)).filter fun n : ℕ =>
        ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)).card : ℝ) ≤
        C * (N : ℝ) ^ (1 - 1 / 2000 : ℝ)) := by
  exact fun f hf hirr hd => OAI.QuarticPowerFree.high_degree_dyadic_tail f hf hirr hd
