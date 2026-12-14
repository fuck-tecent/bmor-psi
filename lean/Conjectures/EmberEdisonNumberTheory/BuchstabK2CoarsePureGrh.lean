import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarsePureGrh.BuchstabSwitchingK2.FiniteSlabs.CoarseCoverSoundness

/-
Master pure-GRH coarse bridge for Buchstab Switching version 3.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarsePureGrh :
    (BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise →
∀ N : ℕ, 10 ^ 1600 ≤ N → N ≤ 10 ^ 25000 → Even N →
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) := by
  intro hGRH N hlo hhi hEven
  exact BuchstabSwitchingK2.FiniteSlabs.coarse_1e1600_to_1e25000_pure_grh hGRH N hlo hhi hEven
