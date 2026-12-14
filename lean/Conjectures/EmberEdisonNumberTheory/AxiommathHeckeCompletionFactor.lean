import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathHeckeCompletionFactor.CompletionFactor

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Hecke/CompletionFactor.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathHeckeCompletionFactor : (∀ (K : Type) [Field K] [NumberField K]
      (m : Ideal (NumberField.RingOfIntegers K)), m ≠ ⊥ →
      let A := fun s : ℂ => (((|NumberField.discr K| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K
      (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
        DifferentiableOn ℂ A {s : ℂ | 0 < s.re} ∧
        DifferentiableOn ℂ (fun s => (A s)⁻¹) {s : ℂ | 0 < s.re}) := by
  intro K _ _ m hm
  exact ⟨fun s hs => DedekindZetaZeroFree.heckeCompletionFactor_ne_zero K m hm s hs,
    DedekindZetaZeroFree.differentiableOn_heckeCompletionFactor K m hm,
    DedekindZetaZeroFree.differentiableOn_inv_heckeCompletionFactor K m hm⟩
