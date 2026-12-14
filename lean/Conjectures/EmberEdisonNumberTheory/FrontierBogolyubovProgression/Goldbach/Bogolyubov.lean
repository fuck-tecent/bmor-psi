import Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression.Goldbach.Defs4
import Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression.Goldbach.BogolyubovAuxReduction
import Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression.Goldbach.BogolyubovAuxBounds
import Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression.Goldbach.BogolyubovAuxPeriods
import Conjectures.EmberEdisonNumberTheory.FrontierBogolyubovProgression.Goldbach.BogolyubovAuxContainment

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Bogolyubov (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical Pointwise

namespace Bogolyubov

theorem cyclicBohrStatement : CyclicBohrStatement := by
  classical
  intro N inst A t hA ht
  have hden : Fintype.card (ZMod N) ≤ 2 ^ t * A.card := by simpa [ZMod.card] using ht
  obtain ⟨T, hT, hsize, hp⟩ := croot_sisask A hA (sumIndicator A) (sumIndicator_bounds A)
    t (t + 5) hden
  obtain ⟨F, hF, hin⟩ := bohr_in_difference A T hA hT t hden (by simpa only [Nat.cast_add,
    Nat.cast_ofNat] using hp)
  refine ⟨F, 16 * 2 ^ t * (F.card + 1), by positivity, ?_, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hin
  · exact bohr_parameters hT.card_pos Fintype.card_pos hsize hF

end Bogolyubov

theorem longProgression_fifthPower (B : Finset ℤ) (D : ℝ)
    (hB : B.Nonempty) (hD : 1 ≤ D) (hdiff : ((B - B).card : ℝ) ≤ D * B.card) :
    ∃ (e : ℤ) (L : ℕ), (L = 0 ∨ e ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) → j * e ∈ (B+B) - (B+B)) ∧
      Real.log B.card ≤ (2 : ℝ)^73 * (1 + Real.log D)^(5 : ℕ) * (1 + Real.log (2 * (L : ℝ) + 1)) :=
  Bogolyubov.integer_progression_of_cyclic Bogolyubov.cyclicBohrStatement B D hB hD hdiff

theorem longProgressionStatement : LongProgressionStatement := by
  refine ⟨(2 : ℝ)^73, by norm_num, ?_⟩
  intro B D hB hD hdiff
  obtain ⟨e, L, he, hm, h⟩ := longProgression_fifthPower B D hB hD hdiff
  refine ⟨e, L, he, hm, h.trans ?_⟩
  have hl : 0 ≤ 1 + Real.log (2 * (L : ℝ) + 1) := by
    have := Real.log_nonneg (show 1 ≤ 2 * (L : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) L])
    linarith
  apply mul_le_mul_of_nonneg_right _ hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.log_nonneg hD]) (by norm_num)

end Goldbach
