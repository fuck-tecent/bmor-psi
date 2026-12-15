import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291OddHarmonicNumerator.Pairing

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/erdos291_wu_yan_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291OddHarmonicNumerator : (∀ p : ℕ, p.Prime → Odd p →
  (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / i).num) := by
  intro p hp hodd
  exact OddHarmonic.odd_prime_dvd_harmonic_num hp hodd
