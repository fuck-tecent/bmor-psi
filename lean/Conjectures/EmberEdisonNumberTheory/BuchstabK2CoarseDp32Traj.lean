import Main
import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32

/-
Coarse DP count trajectory and combined validity, step 32.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp32Traj :
    (∃ (t : BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj),
  BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTrajValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids t ∧
    t.dpStep = 32 ∧
    t.sz = 960 ∧
    t.gW = 192 ∧
    t.gS = 64 ∧
    t.cW = 256 ∧
    t.cS = 96 ∧
    t.cNum = 1 ∧
    t.cDen = 78962960182681) := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_32, ?_⟩
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_32_valid, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  rfl
