import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291OddPrimeProductLimit

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291FinitePrimeProduct : (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (p : Fin m → ℕ),
  Function.Injective p ∧ (∀ i, (p i).Prime ∧ 3 ≤ p i) ∧
    (∏ i, ((1 : ℝ) - 1 / (p i : ℝ))) < ε) := by
  intro ε hε
  have hevent := (tendsto_order.1 Conjectures.EmberEdisonNumberTheory.OeisErdos291OddPrimeProductLimit).2 ε hε
  obtain ⟨N, hN⟩ := hevent.exists
  let s := (Finset.range N).filter fun j => Nat.Prime (j + 3)
  let E : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (by simp)).symm
  let p (i : Fin s.card) : ℕ := (E i).val + 3
  refine ⟨s.card, p, ?_, ?_, ?_⟩
  · intro i j h
    apply E.injective
    apply Subtype.ext
    change (E i).val + 3 = (E j).val + 3 at h
    omega
  · intro i
    exact ⟨(Finset.mem_filter.mp (E i).property).2, by dsimp [p]; omega⟩
  · let f (j : ℕ) : ℝ := 1 - 1 / ((j + 3 : ℕ) : ℝ)
    calc
      (∏ i : Fin s.card, (1 - 1 / (p i : ℝ))) = ∏ j : ↥s, f j.val := by
        exact Fintype.prod_equiv E _ _ (fun _ => rfl)
      _ = ∏ j ∈ s, f j := Finset.prod_attach _ _
      _ = ∏ j ∈ Finset.range N, if Nat.Prime (j + 3) then f j else 1 := by
        exact Finset.prod_filter _ _
      _ < ε := hN
