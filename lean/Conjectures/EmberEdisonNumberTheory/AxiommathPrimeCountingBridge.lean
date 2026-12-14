import Main
import Conjectures.EmberEdisonNumberTheory.AxiommathPrimeCountingBridge.PrimeGapsTheory.NumberTheory.PrimeCountingZMod
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathPrimeCountingBridge :
    (∀ x : ℝ,
    (∀ q a : ℕ, ((({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧
        (p : ℝ) ≤ x} : Set ℕ).ncard : ℕ) : ℝ) =
      LixiangAnalyticNumberTheory.PrimeDistribution.piAP x q a) ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) =
      LixiangAnalyticNumberTheory.PrimeDistribution.piAP x 1 0) := by
  intro x
  have eq_count (q a : ℕ) :
      (Real.primeCountingZMod x q (a : ZMod q) : ℝ) =
        LixiangAnalyticNumberTheory.PrimeDistribution.piAP x q a := by
    unfold LixiangAnalyticNumberTheory.PrimeDistribution.piAP
      LixiangAnalyticNumberTheory.PrimeDistribution.primeCountingAP
    rw [Real.primeCountingZMod_eq_card_finset_range]
    congr 1
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff,
      ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => ⟨⟨h.2.1.one_lt.le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  refine ⟨eq_count, ?_⟩
  exact (Real.primeCountingZMod_one_eq_primeCounting
    (x := x) (a := (0 : ZMod 1))).symm.trans (eq_count 1 0)
