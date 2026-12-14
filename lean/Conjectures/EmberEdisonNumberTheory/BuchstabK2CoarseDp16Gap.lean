import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16Gap_P92

/-
Coarse DP gap trajectory, step 16.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp16Gap :
    (∃ st : ℤ × ℕ × ℕ, BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSnapValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids.primes2980 BuchstabSwitchingK2.FiniteSlabs.coarseGrid_16 960 192 64 (2 * 154) st) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.dp16_gst_154, BuchstabSwitchingK2.FiniteSlabs.dp16_gvalid_154⟩
