import Mathlib
import Conjectures.Cuts.Refute5be6ac18a249c484d791ea11.Part4

/-!
# Refutation of Rado's Boundedness Conjecture (Ben Green, 100 Open Problems, Problem 21)

Adapted from Lynn Hughes's Apache-2.0 formalization
(`LynnAnalytics/Green21-Palomar`, Palomar Registry `PALOMAR-2026-12-14-000057`),
disproving Rado's boundedness conjecture in 32 variables (`Green21.not_green_21`).
-/

theorem Conjectures.Cuts.Refute5be6ac18a249c484d791ea11 : ¬ (by
  classical
  exact
    ∃ B : ℕ → ℕ, ∀ k : ℕ, ∀ a : Fin k → ℤ, (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0) → sInf {r : ℕ | ∃ f : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, f (x i) = f (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0} ≤ B k) := by
  classical
  intro h
  apply Green21.not_green_21
  rcases h with ⟨B, hB⟩
  refine ⟨B, fun k a ha => ?_⟩
  apply hB k a
  intro I hI hs
  exact ha ⟨I, hI, hs⟩
