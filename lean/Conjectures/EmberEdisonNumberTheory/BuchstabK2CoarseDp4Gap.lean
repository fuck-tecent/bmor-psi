import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4Gap_P88

/-
Coarse DP gap trajectory, step 4.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp4Gap :
    (∃ st : ℤ × ℕ × ℕ, BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSnapValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids.primes2980 BuchstabSwitchingK2.FiniteSlabs.coarseGrid_4 960 192 64 (2 * 154) st) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.dp4_gst_154, BuchstabSwitchingK2.FiniteSlabs.dp4_gvalid_154⟩
