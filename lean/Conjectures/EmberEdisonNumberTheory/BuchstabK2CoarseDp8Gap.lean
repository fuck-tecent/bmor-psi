import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8Gap_P89

/-
Coarse DP gap trajectory, step 8.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Gap :
    (∃ st : ℤ × ℕ × ℕ, BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSnapValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids.primes2980 BuchstabSwitchingK2.FiniteSlabs.coarseGrid_8 960 192 64 (2 * 154) st) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.dp8_gst_154, BuchstabSwitchingK2.FiniteSlabs.dp8_gvalid_154⟩
