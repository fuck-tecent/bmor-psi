import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness.Witness
import Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness.IdealNorm

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness : (∀ (K : Type) [Field K] [NumberField K], ∀ (m : ℕ), 0 < m →
  ∀ (a : ℤ), IsCoprime a (m : ℤ) →
  ∀ (β : NumberField.RingOfIntegers K), (Algebra.norm ℤ β).natAbs = m →
  ∀ (allowed : ℕ → Prop),
  (∀ n : ℕ, 0 < n → n < m → n.Coprime m → allowed n →
    (n : ZMod m) ≠ (a : ZMod m) ^ 4 ∧ (n : ZMod m) ≠ -(a : ZMod m) ^ 4) →
  (∀ η : NumberField.RingOfIntegers K,
    (Algebra.norm ℤ ((a : NumberField.RingOfIntegers K) - η * β) : ZMod m) = (a : ZMod m) ^ 4) →
  (∀ η : NumberField.RingOfIntegers K,
    0 < (Algebra.norm ℤ ((a : NumberField.RingOfIntegers K) - η * β)).natAbs ∧
    allowed (Algebra.norm ℤ ((a : NumberField.RingOfIntegers K) - η * β)).natAbs) →
  (∀ η : NumberField.RingOfIntegers K,
    m ≤ (Algebra.norm ℤ ((a : NumberField.RingOfIntegers K) - η * β)).natAbs) ∧
  ¬ (∀ ξ : K, ∃ η : NumberField.RingOfIntegers K, |Algebra.norm ℚ (ξ - (η : K))| < 1)) := by
  intro K _ _ m hm a ha β hβ allowed hw hcongr hmem
  exact QuarticWitness.heilbronn_obstruction hm a ha β hβ allowed
    ((QuarticWitness.isHeilbronnWitness_iff m a allowed).2 hw) hcongr hmem
