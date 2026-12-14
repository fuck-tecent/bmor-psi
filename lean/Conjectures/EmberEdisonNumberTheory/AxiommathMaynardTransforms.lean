import Main
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms.PrimeGapsTheory.ArithmeticFunction.LYTransform.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms :
    (∀ (k R W : ℕ) (l : (Fin k → ℕ) →₀ ℝ),
    (∀ d, l d ≠ 0 → (Finset.univ.prod d) ≤ R ∧
      (Finset.univ.prod d).Coprime W ∧ Squarefree (Finset.univ.prod d)) →
    ∃ y : (Fin k → ℕ) →₀ ℝ,
      (∀ r, y r =
        (Finset.univ.prod (fun i => (ArithmeticFunction.moebius (r i) : ℝ) *
          (Nat.totient (r i) : ℝ))) *
        l.sum (fun d ld => if ∀ i, r i ∣ d i then ld / (Finset.univ.prod d : ℕ) else 0)) ∧
      (∀ r, y r ≠ 0 → (Finset.univ.prod r) ≤ R ∧
        (Finset.univ.prod r).Coprime W ∧ Squarefree (Finset.univ.prod r))) := by
  intro k R W l h
  have hs : l.HasPermissibleSupport R W := Finsupp.hasPermissibleSupport_iff_forall.mpr h
  refine ⟨PrimeGaps.lToY l, ?_, Finsupp.hasPermissibleSupport_iff_forall.mp hs.lToY⟩
  intro r
  simpa only [Nat.cast_prod, Int.cast_prod, Int.cast_mul, Int.cast_natCast] using
    (PrimeGaps.lToY_apply (r := r) hs)
