import Main
import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Traj.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8

/-
Coarse DP count trajectory and combined validity, step 8.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseDp8Traj :
    (∃ (t : BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTraj),
  BuchstabSwitchingK2.FiniteSlabs.CoarseDpGridTrajValid BuchstabSwitchingK2.FiniteSlabs.coarseSharedGrids t ∧
    t.dpStep = 8 ∧
    t.sz = 960 ∧
    t.gW = 192 ∧
    t.gS = 64 ∧
    t.cW = 256 ∧
    t.cS = 96 ∧
    t.cNum = 25 ∧
    t.cDen = 74524) := by
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_8, ?_⟩
  refine ⟨BuchstabSwitchingK2.FiniteSlabs.coarseDpTraj_8_valid, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  rfl
