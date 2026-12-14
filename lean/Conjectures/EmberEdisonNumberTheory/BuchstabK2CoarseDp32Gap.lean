import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Gap.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32Gap_P90

/-
Coarse DP gap trajectory, step 32.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Gap :
    (∃ st : ℤ × ℕ × ℕ, BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSnapValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids.primes2980 BuchstabSwitchingK2.FiniteSlabs.coarseGrid_32 960 192 64 (2 * 144) st) := by
  exact ⟨BuchstabSwitchingK2.FiniteSlabs.dp32_gst_144, BuchstabSwitchingK2.FiniteSlabs.dp32_gvalid_144⟩
